# Sigillum

Systems software should not force a choice between bare-metal performance and mathematical certainty.

**Sigillum** is a systems programming language that unites deterministic memory safety and native formal verification in a single compiler. No garbage collector.

## What I want

- **Proofs cost nothing at runtime.** Every theorem, refinement, and invariant is checked at compile time and erased before code generation—producing leaner, faster binaries with redundant checks proven away.
- **Memory safety is the floor, not the ceiling.** Ownership and linear/affine types guarantee deterministic resource control and data-race freedom by construction.
- **Mathematics lives beside the code.** Specifications and machine-checked proofs are first-class citizens of the language, not an afterthought translated into another tool.
- **Gradual rigor, pragmatic ergonomics.** Write fast, safe systems code out of the gate; seal critical invariants with full mathematical proofs wherever failure is not an option.
- **If it compiles, it is sealed.**

## Status

Early design and specification phase.

## License

Licensed under the [MIT License](LICENSE).
