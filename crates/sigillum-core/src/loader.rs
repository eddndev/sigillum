//! Multi-file external module loader and on-demand embedded `core` stdlib injector.

use std::collections::HashSet;
use std::path::{Path, PathBuf};

use diagnostics::{Diagnostic, DiagnosticBag, SourceMap, Span};
use lexer::{Interner, Symbol};
use parser::{Item, ModDecl, Program, UseTree, Visibility, parse_source_with_base};

use crate::stdlib;

/// Derive a module search directory from a virtual or on-disk source name.
///
/// Only returns `Some(dir)` when `name` has a `.sgl` extension and its parent
/// directory exists on disk.
pub fn derive_mod_dir_from_name(name: &str) -> Option<PathBuf> {
    let path = Path::new(name);
    if path.extension().and_then(|e| e.to_str()) != Some("sgl") {
        return None;
    }
    let parent = path.parent()?;
    let dir = if parent.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent
    };
    if dir.is_dir() {
        Some(dir.to_path_buf())
    } else {
        None
    }
}

/// Expand all out-of-line `mod foo;` declarations recursively from disk,
/// and inject the embedded verified `core` stdlib on demand if referenced.
pub fn expand_modules(
    program: &mut Program,
    root_file: Option<&Path>,
    mod_dir: Option<&Path>,
    source_map: &mut SourceMap,
    interner: &mut Interner,
    diags: &mut DiagnosticBag,
    next_expr_id: &mut u32,
) {
    let mut active_stack: Vec<PathBuf> = Vec::new();
    let mut loaded_files: HashSet<PathBuf> = HashSet::new();

    if let Some(rf) = root_file
        && rf.is_file()
    {
        let canonical = std::fs::canonicalize(rf).unwrap_or_else(|_| rf.to_path_buf());
        active_stack.push(canonical.clone());
        loaded_files.insert(canonical);
    }

    expand_items(
        &mut program.items,
        mod_dir,
        source_map,
        interner,
        diags,
        next_expr_id,
        &mut active_stack,
        &mut loaded_files,
    );

    // On-demand embedded `core`: zero overhead when `core` is unused or shadowed at root.
    if let Some(core_sym) = interner.lookup("core")
        && !root_declares_name(&program.items, core_sym)
    {
        inject_embedded_core(program, core_sym, source_map, interner, diags, next_expr_id);
    }
}

#[allow(clippy::too_many_arguments)]
fn expand_items(
    items: &mut [Item],
    mod_dir: Option<&Path>,
    source_map: &mut SourceMap,
    interner: &mut Interner,
    diags: &mut DiagnosticBag,
    next_expr_id: &mut u32,
    active_stack: &mut Vec<PathBuf>,
    loaded_files: &mut HashSet<PathBuf>,
) {
    for item in items {
        let Item::Mod(m) = item else {
            continue;
        };
        let mod_name = interner.resolve(m.name).to_string();
        let child_dir = mod_dir.map(|d| d.join(&mod_name));

        if let Some(sub_items) = &mut m.items {
            expand_items(
                sub_items,
                child_dir.as_deref(),
                source_map,
                interner,
                diags,
                next_expr_id,
                active_stack,
                loaded_files,
            );
            continue;
        }

        let Some(dir) = mod_dir else {
            diags.push(
                Diagnostic::error(
                    format!(
                        "missing module file for `mod {mod_name};`: no source directory available"
                    ),
                    m.span,
                )
                .with_code("E0211"),
            );
            m.items = Some(Vec::new());
            continue;
        };

        let file_cand = dir.join(format!("{mod_name}.sgl"));
        let dir_cand = dir.join(&mod_name).join("mod.sgl");
        let has_file = file_cand.is_file();
        let has_dir = dir_cand.is_file();

        if has_file && has_dir {
            diags.push(
                Diagnostic::error(
                    format!(
                        "ambiguous module `{mod_name}`: both `{}` and `{}` exist",
                        file_cand.display(),
                        dir_cand.display()
                    ),
                    m.span,
                )
                .with_code("E0212"),
            );
            m.items = Some(Vec::new());
            continue;
        }

        if !has_file && !has_dir {
            diags.push(
                Diagnostic::error(
                    format!(
                        "missing module file for `mod {mod_name};`: expected `{}` or `{}`",
                        file_cand.display(),
                        dir_cand.display()
                    ),
                    m.span,
                )
                .with_code("E0211"),
            );
            m.items = Some(Vec::new());
            continue;
        }

        let chosen = if has_file { file_cand } else { dir_cand };
        let canonical = std::fs::canonicalize(&chosen).unwrap_or_else(|_| chosen.clone());

        if active_stack.contains(&canonical) {
            diags.push(
                Diagnostic::error(
                    format!(
                        "cyclic module dependency while loading `mod {mod_name};` from `{}`",
                        chosen.display()
                    ),
                    m.span,
                )
                .with_code("E0213"),
            );
            m.items = Some(Vec::new());
            continue;
        }

        if loaded_files.contains(&canonical) {
            diags.push(
                Diagnostic::error(
                    format!(
                        "duplicate module file load for `mod {mod_name};` from `{}`",
                        chosen.display()
                    ),
                    m.span,
                )
                .with_code("E0213"),
            );
            m.items = Some(Vec::new());
            continue;
        }

        let src = match std::fs::read_to_string(&chosen) {
            Ok(s) => s,
            Err(e) => {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "failed to read module `{mod_name}` from `{}`: {e}",
                            chosen.display()
                        ),
                        m.span,
                    )
                    .with_code("E0211"),
                );
                m.items = Some(Vec::new());
                continue;
            }
        };

        let file_id = source_map.add_path(&chosen, src);
        let (mut sub_prog, sub_diags, new_next) = {
            let src_ref = source_map.get(file_id).unwrap().source();
            parse_source_with_base(file_id, src_ref, interner, *next_expr_id)
        };
        *next_expr_id = new_next;
        diags.extend(sub_diags);

        active_stack.push(canonical.clone());
        loaded_files.insert(canonical);
        expand_items(
            &mut sub_prog.items,
            child_dir.as_deref(),
            source_map,
            interner,
            diags,
            next_expr_id,
            active_stack,
            loaded_files,
        );
        active_stack.pop();

        m.items = Some(sub_prog.items);
    }
}

fn root_declares_name(items: &[Item], name: Symbol) -> bool {
    items.iter().any(|item| match item {
        Item::Fn(d) => d.name == name,
        Item::ExternBlock(eb) => eb.fns.iter().any(|f| f.name == name),
        Item::Struct(d) => d.name == name,
        Item::Enum(d) => d.name == name,
        Item::Trait(d) => d.name == name,
        Item::Impl(_) => false,
        Item::Theorem(d) => d.name == name,
        Item::Axiom(d) => d.name == name,
        Item::Const(d) => d.name == name,
        Item::TypeAlias(d) => d.name == name,
        Item::Mod(d) => d.name == name,
        Item::Use(u) => use_tree_binds_name(&u.tree, name),
        Item::Error { .. } => false,
    })
}

fn use_tree_binds_name(tree: &UseTree, target: Symbol) -> bool {
    match tree {
        UseTree::Name { name, alias, .. } => alias.unwrap_or(*name) == target,
        UseTree::Path { tree, .. } => use_tree_binds_name(tree, target),
        UseTree::Group { items, .. } => items.iter().any(|t| use_tree_binds_name(t, target)),
    }
}

fn inject_embedded_core(
    program: &mut Program,
    core_sym: Symbol,
    source_map: &mut SourceMap,
    interner: &mut Interner,
    diags: &mut DiagnosticBag,
    next_expr_id: &mut u32,
) {
    let core_mod_fid = source_map.add_file(stdlib::CORE_MOD_PATH, stdlib::CORE_MOD);
    let (mut core_prog, core_diags, new_next) = {
        let src_ref = source_map.get(core_mod_fid).unwrap().source();
        parse_source_with_base(core_mod_fid, src_ref, interner, *next_expr_id)
    };
    *next_expr_id = new_next;
    diags.extend(core_diags);

    for item in &mut core_prog.items {
        let Item::Mod(sub_m) = item else {
            continue;
        };
        if sub_m.items.is_some() {
            continue;
        }
        let sub_name = interner.resolve(sub_m.name).to_string();
        if let Some((vpath, sub_src)) = stdlib::core_submodule_source(&sub_name) {
            let sub_fid = source_map.add_file(vpath, sub_src);
            let (sub_prog, sub_diags, sub_next) = {
                let src_ref = source_map.get(sub_fid).unwrap().source();
                parse_source_with_base(sub_fid, src_ref, interner, *next_expr_id)
            };
            *next_expr_id = sub_next;
            diags.extend(sub_diags);
            sub_m.items = Some(sub_prog.items);
        } else {
            sub_m.items = Some(Vec::new());
        }
    }

    program.items.insert(
        0,
        Item::Mod(ModDecl {
            docs: Vec::new(),
            attrs: Vec::new(),
            vis: Visibility::Private,
            name: core_sym,
            items: Some(core_prog.items),
            span: Span::new(core_mod_fid, 0, 0),
        }),
    );
}
