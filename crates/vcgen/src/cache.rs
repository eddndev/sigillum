//! Pure-Rust FIPS 180-4 SHA-256 and content-addressed incremental VC disk cache.
//!
//! Zero external crates: hashes `(CACHE_SCHEMA_VERSION, lean_version, unit_lean_source)`
//! into a 64-character hex digest and stores atomic `.ok` marker files under
//! `<cache_dir>/<key[..2]>/<key>.ok`. Only fully proved, unsupported-free units are
//! ever cached; all I/O and format errors degrade gracefully to cache misses.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

/// Bump this constant whenever cache key framing or marker semantics change.
pub const CACHE_SCHEMA_VERSION: &str = "sigillum-vc-cache-v1";

const CACHE_MARKER_MAGIC: &str = "sigillum-vc-ok-v1";

static LEAN_VERSION: OnceLock<Option<String>> = OnceLock::new();
static CACHE_TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Initial SHA-256 hash values (FIPS 180-4 section 5.3.3).
const INITIAL_STATE: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// SHA-256 round constants (FIPS 180-4 section 4.2.2).
const K: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

/// Streaming pure-Rust FIPS 180-4 SHA-256 hasher.
#[derive(Clone, Debug)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    /// Create a fresh SHA-256 hasher initialized to the FIPS 180-4 IV.
    pub fn new() -> Self {
        Self {
            state: INITIAL_STATE,
            buf: [0u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    /// Feed an arbitrary chunk of bytes into the hasher.
    pub fn update(&mut self, mut data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);

        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];

            if self.buf_len == 64 {
                let block = self.buf;
                self.compress(&block);
                self.buf_len = 0;
            }
        }

        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            self.compress(&block);
            data = &data[64..];
        }

        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    /// Finalize the digest and return the 32-byte SHA-256 hash.
    pub fn finalize(mut self) -> [u8; 32] {
        let total_bits = self.total_len.wrapping_mul(8);

        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;

        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            let block = self.buf;
            self.compress(&block);
            self.buf_len = 0;
        }

        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&total_bits.to_be_bytes());
        let block = self.buf;
        self.compress(&block);

        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;

        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        self.state[0] = self.state[0].wrapping_add(a);
        self.state[1] = self.state[1].wrapping_add(b);
        self.state[2] = self.state[2].wrapping_add(c);
        self.state[3] = self.state[3].wrapping_add(d);
        self.state[4] = self.state[4].wrapping_add(e);
        self.state[5] = self.state[5].wrapping_add(f);
        self.state[6] = self.state[6].wrapping_add(g);
        self.state[7] = self.state[7].wrapping_add(h);
    }
}

/// Compute the 32-byte SHA-256 digest of `data`.
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(data);
    hasher.finalize()
}

/// Compute the lowercase 64-character hex SHA-256 digest of `data`.
pub fn sha256_hex(data: &[u8]) -> String {
    bytes_to_hex(&sha256_bytes(data))
}

fn bytes_to_hex(bytes: &[u8; 32]) -> String {
    let mut out = String::with_capacity(64);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Query `lean --version` once per process and cache the trimmed version string.
pub fn lean_version_string() -> Option<&'static str> {
    LEAN_VERSION
        .get_or_init(|| {
            let output = Command::new("lean").arg("--version").output().ok()?;
            if !output.status.success() {
                return None;
            }
            let raw = String::from_utf8_lossy(&output.stdout);
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                None
            } else {
                Some(trimmed.to_string())
            }
        })
        .as_deref()
}

/// Compute a domain-separated, length-prefixed SHA-256 cache key for a single Lean verification unit.
pub fn compute_unit_cache_key(lean_version: &str, unit_lean_source: &str) -> String {
    let mut hasher = Sha256::new();
    for field in [CACHE_SCHEMA_VERSION, lean_version, unit_lean_source] {
        hasher.update(&(field.len() as u64).to_le_bytes());
        hasher.update(field.as_bytes());
    }
    bytes_to_hex(&hasher.finalize())
}

/// Resolve the on-disk VC cache directory in priority order:
/// 1. `explicit`
/// 2. `$SIGILLUM_CACHE_DIR`
/// 3. `$XDG_CACHE_HOME/sigillum/vc-cache`
/// 4. `$HOME/.cache/sigillum/vc-cache`
/// 5. `std::env::temp_dir()/sigillum-vc-cache`
pub fn resolve_cache_dir(explicit: Option<&Path>) -> PathBuf {
    if let Some(dir) = explicit {
        return dir.to_path_buf();
    }
    if let Some(dir) = std::env::var_os("SIGILLUM_CACHE_DIR")
        && !dir.is_empty()
    {
        return PathBuf::from(dir);
    }
    if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        return PathBuf::from(xdg).join("sigillum").join("vc-cache");
    }
    if let Some(home) = std::env::var_os("HOME")
        && !home.is_empty()
    {
        return PathBuf::from(home)
            .join(".cache")
            .join("sigillum")
            .join("vc-cache");
    }
    std::env::temp_dir().join("sigillum-vc-cache")
}

fn cache_entry_path(cache_dir: &Path, key: &str) -> Option<PathBuf> {
    if key.len() < 2 || !key.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    Some(cache_dir.join(&key[..2]).join(format!("{key}.ok")))
}

/// Look up a cached unit proof marker at `<cache_dir>/<key[..2]>/<key>.ok`.
///
/// Returns `true` only if the marker exists and matches the exact expected format
/// and proved VC count. Any I/O or format error degrades gracefully to `false`.
pub fn lookup_cached_unit(cache_dir: &Path, key: &str, expected_proved_vcs: usize) -> bool {
    let Some(path) = cache_entry_path(cache_dir, key) else {
        return false;
    };
    let Ok(contents) = std::fs::read_to_string(&path) else {
        return false;
    };
    contents == format!("{CACHE_MARKER_MAGIC}\nproved={expected_proved_vcs}\n")
}

/// Atomically persist a proved unit marker to `<cache_dir>/<key[..2]>/<key>.ok`.
///
/// Must ONLY be called after Lean 4 succeeds with zero unsupported obligations.
/// All filesystem errors degrade gracefully without panicking or failing compilation.
pub fn store_cached_unit(cache_dir: &Path, key: &str, proved_vcs: usize) {
    let Some(path) = cache_entry_path(cache_dir, key) else {
        return;
    };
    let Some(parent) = path.parent() else {
        return;
    };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }

    let seq = CACHE_TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let tmp_path = parent.join(format!(".tmp.{pid}.{seq}"));
    let payload = format!("{CACHE_MARKER_MAGIC}\nproved={proved_vcs}\n");

    if std::fs::write(&tmp_path, payload).is_err() {
        let _ = std::fs::remove_file(&tmp_path);
        return;
    }
    if std::fs::rename(&tmp_path, &path).is_err() {
        let _ = std::fs::remove_file(&tmp_path);
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::*;

    static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempCacheDir {
        path: PathBuf,
    }

    impl TempCacheDir {
        fn new(prefix: &str) -> Self {
            let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("{prefix}_{}_{seq}", std::process::id()));
            let _ = std::fs::remove_dir_all(&path);
            std::fs::create_dir_all(&path).expect("create temp cache dir");
            Self { path }
        }
    }

    impl Drop for TempCacheDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.path);
        }
    }

    #[test]
    fn sha256_matches_nist_test_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );

        let thousand_a = vec![b'a'; 1000];
        assert_eq!(
            sha256_hex(&thousand_a),
            "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
        );

        // Multi-chunk streaming across block boundaries must equal single-shot hashing.
        for chunk_size in [1usize, 3, 7, 16, 55, 56, 63, 64, 65, 128] {
            let mut h = Sha256::new();
            for chunk in thousand_a.chunks(chunk_size) {
                h.update(chunk);
            }
            assert_eq!(
                h.finalize(),
                sha256_bytes(&thousand_a),
                "streaming mismatch for chunk size {chunk_size}"
            );
        }
    }

    #[test]
    fn cache_key_is_sensitive_to_version_source_and_framing() {
        let k1 = compute_unit_cache_key("Lean 4.37.1", "theorem vc_u0 : True := by trivial");
        let k2 = compute_unit_cache_key("Lean 4.38.0", "theorem vc_u0 : True := by trivial");
        let k3 = compute_unit_cache_key("Lean 4.37.1", "theorem vc_u0 : True := by omega");
        // Length-prefix domain separation prevents boundary ambiguity (`"ab" + "c"` != `"a" + "bc"`).
        let k4 = compute_unit_cache_key("ab", "c");
        let k5 = compute_unit_cache_key("a", "bc");

        assert_eq!(k1.len(), 64);
        assert_ne!(k1, k2);
        assert_ne!(k1, k3);
        assert_ne!(k4, k5);
        assert_eq!(
            k1,
            compute_unit_cache_key("Lean 4.37.1", "theorem vc_u0 : True := by trivial")
        );
    }

    #[test]
    fn cache_roundtrip_and_corruption_degrade_gracefully() {
        let tmp = TempCacheDir::new("sigillum_cache_unit");
        let key = compute_unit_cache_key("Lean 4.37.1", "theorem vc_u0 : True := by trivial");

        assert!(!lookup_cached_unit(&tmp.path, &key, 3));

        store_cached_unit(&tmp.path, &key, 3);
        assert!(lookup_cached_unit(&tmp.path, &key, 3));
        // Wrong VC count must miss.
        assert!(!lookup_cached_unit(&tmp.path, &key, 2));
        assert!(!lookup_cached_unit(&tmp.path, &key, 4));

        // Corrupt the marker file -> must gracefully miss.
        let marker_path = tmp.path.join(&key[..2]).join(format!("{key}.ok"));
        assert!(marker_path.exists());
        std::fs::write(&marker_path, "corrupted-magic\nproved=3\n").expect("write corrupt marker");
        assert!(!lookup_cached_unit(&tmp.path, &key, 3));

        // Truncated marker file -> must gracefully miss.
        std::fs::write(&marker_path, "sigillum-vc-ok-v1\n").expect("write truncated marker");
        assert!(!lookup_cached_unit(&tmp.path, &key, 3));

        // Invalid / path-traversal keys -> must gracefully miss and never panic.
        assert!(!lookup_cached_unit(&tmp.path, "", 1));
        assert!(!lookup_cached_unit(&tmp.path, "../escape", 1));
        store_cached_unit(&tmp.path, "../escape", 1);

        // Explicit cache directory takes highest priority.
        assert_eq!(resolve_cache_dir(Some(&tmp.path)), tmp.path);
    }
}
