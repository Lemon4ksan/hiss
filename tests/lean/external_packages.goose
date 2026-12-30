// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: short_owner_repo_cache_ok
// CHECK: github_host_cache_ok
// CHECK: commit_hash_12_cache_ok
// CHECK: branch_slash_cache_ok
// CHECK: deep_url_hex8_cache_ok
// CHECK: subpkg_dot_import_ok
// CHECK: pkg_map_name_override_ok
// CHECK: pkg_map_source_override_ok
// CHECK: umbrella_selective_ok
// CHECK: missing_pkg_warns_ok
// CHECK: module_file_only_ok
// CHECK: pkg_entry_in_root_only_ok
// CHECK: import_under_pkg_root_only_ok
// CHECK: path_source_no_fallback_ok
// CHECK: escaped_ref_cache_ok
// CHECK: escaped_lock_suffix_cache_ok
// CHECK: escaped_layout_first_ok

import std;
import os;
import hiss from "../..";

fn has_sub(s: const u8[:], sub: const u8[:]) -> bool {
    guard sub.len <= s.len else { return false; }
    for i in s.len {
        let tail = s[i..];
        guard sub.len <= tail.len else { return false; }
        if tail[..sub.len] == sub { return true; }
    }
    return false;
}

fn require_sub(out: const u8[:], needle: const u8[:], label: const u8[:]) {
    if !has_sub(out, needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out);
        exit(1);
    }
}

fn require_not_sub(out: const u8[:], needle: const u8[:], label: const u8[:]) {
    if has_sub(out, needle) {
        print(label, " unexpectedly contained: ", needle, "\nOUT:\n", out);
        exit(1);
    }
}

fn parent_dir(path: const u8[:], out: u8[>..]&) {
    out.clear();
    var last: i64 = -1;
    for i in path.len {
        if path[i] == '/' || path[i] == '\\' { last = i; }
    }
    if last >= 0 {
        out.append(path[..last]);
    } else {
        out.append(".");
    }
}

fn join2(a: const u8[:], b: const u8[:], out: u8[>..]&) {
    out.clear();
    out.append(a);
    out.append("/");
    out.append(b);
}

fn mkdir_p(base: const u8[:], rel: const u8[:], out: u8[>..]&) {
    out.clear();
    out.append(base);
    assert(make_dir(out[..]));
    var start: i64 = 0;
    for i in rel.len {
        if rel[i] == '/' {
            if i > start {
                out.push('/');
                out.append(rel[start..i]);
                assert(make_dir(out[..]));
            }
            start = i + 1;
        }
    }
    if start < rel.len {
        out.push('/');
        out.append(rel[start..]);
        assert(make_dir(out[..]));
    }
}

fn set_bounded<B>(dst: B&, src: const u8[:]) {
    dst.clear();
    for b in src {
        assert(dst.len < dst.cap);
        dst.push(b);
    }
}

fn run_ext_case(
    root:      const u8[:],
    path:      const u8[:],
    cache_dir: const u8[:],
    pkg_map:   const u8[:],
    out:       u8[>..]&,
    diags:     u8[>..]&,
) -> bool, bool {
    var opts = hiss::default_emit_options();
    opts.follow_imports = true;
    set_bounded(opts.root_dir, root);
    set_bounded(opts.cache_dir, cache_dir);
    set_bounded(opts.pkg_map, pkg_map);
    return hiss::lean_of_file_opts(path, opts, out, diags);
}

fn write_pkg_tree(pkg_root: const u8[:], tag_const: const u8[:]) {
    var core_dir: u8[>..] = [];
    mkdir_p(pkg_root, "core", core_dir);
    var p: u8[>..] = [];
    join2(pkg_root, "tmath.goose", p);
    assert(write_file(p[..], "namespace tmath;\nimport core.ops;\nfn bump(x: u64) -> u64 { return add_k(x); }\n"));
    join2(core_dir[..], "ops.goose", p);
    var body: u8[>..] = [];
    body.append("namespace tmath;\nconst K_VAL: u64 = ");
    body.append(tag_const);
    body.append(";\nfn add_k(x: u64) -> u64 { return x + K_VAL; }\n");
    assert(write_file(p[..], body[..]));
    join2(pkg_root, "extra.goose", p);
    assert(write_file(p[..], "namespace tmath_extra;\nfn twice(x: u64) -> u64 { return x + x; }\n"));
}

fn main() {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); }
    else { pfx.append("."); }
    var base: u8[>..] = [];
    parent_dir(pfx[..], base);

    var cache:    u8[>..] = [];
    var proj:     u8[>..] = [];
    var proj_c:   u8[>..] = [];
    var pkg_v1:   u8[>..] = [];
    var pkg_sha:  u8[>..] = [];
    var pkg_br:   u8[>..] = [];
    var pkg_deep: u8[>..] = [];
    var pkg_mapd: u8[>..] = [];
    mkdir_p(base[..], "extpkg_cache", cache);
    mkdir_p(base[..], "extpkg_proj", proj);
    mkdir_p(proj[..], "core", proj_c);
    mkdir_p(cache[..], "github.com/Acme/tiny-math/v0.1.0", pkg_v1);
    mkdir_p(cache[..], "github.com/Acme/tiny-math/0123456789ab", pkg_sha);
    mkdir_p(cache[..], "github.com/Acme/tiny-math/release_v1", pkg_br);
    mkdir_p(cache[..], "tiny-math-df922561/v0.1.0", pkg_deep);
    mkdir_p(base[..], "extpkg_local_map", pkg_mapd);

    // Local project has its own core/ops.goose with a DIFFERENT constant (999)
    // to verify external package-root isolation.
    var p: u8[>..] = [];
    join2(proj_c[..], "ops.goose", p);
    assert(write_file(p[..], "namespace local_core;\nconst K_VAL: u64 = 999;\nfn add_k(x: u64) -> u64 { return x + K_VAL; }\n"));

    write_pkg_tree(pkg_v1[..], "41");
    write_pkg_tree(pkg_sha[..], "42");
    write_pkg_tree(pkg_br[..], "43");
    write_pkg_tree(pkg_deep[..], "44");
    write_pkg_tree(pkg_mapd[..], "77");

    var out:   u8[>..] = [];
    var diags: u8[>..] = [];

    // 1. Short Owner/Repo@tag form + package-root isolation.
    join2(proj[..], "m_short.goose", p);
    assert(write_file(p[..], "import tmath from \"Acme/tiny-math@v0.1.0\";\nfn f(x: u64) -> u64 { return tmath::bump(x); }\n"));
    let io1, c1 = run_ext_case(proj[..], p[..], cache[..], "", out, diags);
    assert(io1 && c1);
    require_sub(out[..], "def K_VAL : UInt64 := 41", "short_owner_repo_cache_ok");
    require_not_sub(out[..], "999", "short_owner_repo_cache_ok");
    print("short_owner_repo_cache_ok");

    // 2. Full github.com/Owner/Repo@tag form.
    join2(proj[..], "m_gh.goose", p);
    assert(write_file(p[..], "import tmath from \"github.com/Acme/tiny-math@v0.1.0\";\nfn f(x: u64) -> u64 { return tmath::bump(x); }\n"));
    let io2, c2 = run_ext_case(proj[..], p[..], cache[..], "", out, diags);
    assert(io2 && c2);
    require_sub(out[..], "def K_VAL : UInt64 := 41", "github_host_cache_ok");
    print("github_host_cache_ok");

    // 3. 40-char commit hash truncated to 12 chars.
    join2(proj[..], "m_sha.goose", p);
    assert(write_file(p[..], "import tmath from \"Acme/tiny-math@0123456789abcdef0123456789abcdef01234567\";\nfn f(x: u64) -> u64 { return tmath::bump(x); }\n"));
    let io3, c3 = run_ext_case(proj[..], p[..], cache[..], "", out, diags);
    assert(io3 && c3);
    require_sub(out[..], "def K_VAL : UInt64 := 42", "commit_hash_12_cache_ok");
    print("commit_hash_12_cache_ok");

    // 4. Branch with '/' normalized to '_'.
    join2(proj[..], "m_br.goose", p);
    assert(write_file(p[..], "import tmath from \"Acme/tiny-math@release/v1\";\nfn f(x: u64) -> u64 { return tmath::bump(x); }\n"));
    let io4, c4 = run_ext_case(proj[..], p[..], cache[..], "", out, diags);
    assert(io4 && c4);
    require_sub(out[..], "def K_VAL : UInt64 := 43", "branch_slash_cache_ok");
    print("branch_slash_cache_ok");

    // 5. Deep URL (>2 slashes) hashed as <repo>-<hex8(url)>/<ref>.
    join2(proj[..], "m_deep.goose", p);
    assert(write_file(p[..], "import tmath from \"gitlab.com/org/sub/tiny-math@v0.1.0\";\nfn f(x: u64) -> u64 { return tmath::bump(x); }\n"));
    let io5, c5 = run_ext_case(proj[..], p[..], cache[..], "", out, diags);
    assert(io5 && c5);
    require_sub(out[..], "def K_VAL : UInt64 := 44", "deep_url_hex8_cache_ok");
    print("deep_url_hex8_cache_ok");

    // 6. Submodule dot import of declared external package (`import tmath.extra;`).
    join2(proj[..], "m_sub.goose", p);
    assert(write_file(p[..], "import tmath from \"Acme/tiny-math@v0.1.0\";\nimport tmath.extra;\nfn f(x: u64) -> u64 { return tmath_extra::twice(tmath::bump(x)); }\n"));
    let io6, c6 = run_ext_case(proj[..], p[..], cache[..], "", out, diags);
    assert(io6 && c6);
    require_sub(out[..], "def twice", "subpkg_dot_import_ok");
    require_sub(out[..], "def K_VAL : UInt64 := 41", "subpkg_dot_import_ok");
    print("subpkg_dot_import_ok");

    // 7. --pkg-map name=path override for offline verification.
    var pm1: u8[>..] = [];
    pm1.append("tmath=");
    pm1.append(pkg_mapd[..]);
    join2(proj[..], "m_map1.goose", p);
    assert(write_file(p[..], "import tmath from \"Acme/missing@v9.9.9\";\nfn f(x: u64) -> u64 { return tmath::bump(x); }\n"));
    let io7, c7 = run_ext_case(proj[..], p[..], "", pm1[..], out, diags);
    assert(io7 && c7);
    require_sub(out[..], "def K_VAL : UInt64 := 77", "pkg_map_name_override_ok");
    print("pkg_map_name_override_ok");

    // 8. --pkg-map source=path override.
    var pm2: u8[>..] = [];
    pm2.append("Acme/missing@v9.9.9=");
    pm2.append(pkg_mapd[..]);
    let io8, c8 = run_ext_case(proj[..], p[..], "", pm2[..], out, diags);
    assert(io8 && c8);
    require_sub(out[..], "def K_VAL : UInt64 := 77", "pkg_map_source_override_ok");
    print("pkg_map_source_override_ok");

    // 9. Selective umbrella preloading skips unrelated subsystems in umbrella root.
    var umb_root:  u8[>..] = [];
    var umb_sub_a: u8[>..] = [];
    var umb_other: u8[>..] = [];
    var umb_sub_b: u8[>..] = [];
    mkdir_p(base[..], "goose-demo", umb_root);
    mkdir_p(umb_root[..], "sub_a", umb_sub_a);
    mkdir_p(umb_root[..], "other", umb_other);
    mkdir_p(umb_root[..], "sub_b", umb_sub_b);
    join2(umb_root[..], "demo.goose", p);
    assert(write_file(p[..], "namespace demo;\nimport sub_a.leaf;\nimport other.helper;\nimport sub_b.unrelated;\n"));
    join2(umb_other[..], "helper.goose", p);
    assert(write_file(p[..], "namespace demo_other;\nfn inc(x: u64) -> u64 { return x + 1; }\n"));
    join2(umb_sub_b[..], "unrelated.goose", p);
    // Unrelated subsystem defines a duplicate global `inc` in a different namespace that would trigger collision mangling if eagerly loaded.
    assert(write_file(p[..], "namespace demo_sub_b;\nfn inc(x: u64) -> u64 { return x + 2; }\n"));
    join2(umb_sub_a[..], "leaf.goose", p);
    assert(write_file(p[..], "namespace demo_sub_a;\nnamespace other = demo_other;\nfn use_inc(x: u64) -> u64 { return other::inc(x); }\n"));
    let io9, c9 = run_ext_case(umb_root[..], p[..], "", "", out, diags);
    assert(io9 && c9);
    require_sub(out[..], "def inc (x : UInt64) : UInt64", "umbrella_selective_ok");
    require_not_sub(out[..], "demo_sub_b", "umbrella_selective_ok");
    print("umbrella_selective_ok");

    // 10. Missing external package warns and skips caller fail-closed.
    join2(proj[..], "m_miss.goose", p);
    assert(write_file(p[..], "import ghost from \"Acme/no-such-repo@v0.0.1\";\nfn f(x: u64) -> u64 { return ghost::nope(x); }\n"));
    let io10, c10 = run_ext_case(proj[..], p[..], cache[..], "", out, diags);
    assert(io10 && !c10);
    require_sub(diags[..], "imported module not found", "missing_pkg_warns_ok");
    require_sub(out[..], "call to unknown or stdlib fn ghost::nope", "missing_pkg_warns_ok");
    print("missing_pkg_warns_ok");

    check_goose_lookup(base[..]);
    check_cache_layouts(proj[..], cache[..]);
}

// A git source's directory in goose's cache: goose after v2026.6 escapes a
// ref that is no commit (`V1` is `~561`), where goose v2026.6 wrote it as it
// is, its separators made `_` (`release/v1` is `release_v1`, above). A
// checkout in either is found, the escaped one first.
fn check_cache_layouts(proj: const u8[:], cache: const u8[:]) {
    var dir:   u8[>..] = [];
    var p:     u8[>..] = [];
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    mkdir_p(cache, "github.com/Acme/tiny-math/~561", dir);
    write_pkg_tree(dir[..], "45");
    mkdir_p(cache, "github.com/Acme/tiny-math/v1~2elock", dir);
    write_pkg_tree(dir[..], "46");
    mkdir_p(cache, "github.com/Acme/tiny-math/~42eta", dir);
    write_pkg_tree(dir[..], "47");
    mkdir_p(cache, "github.com/Acme/tiny-math/Beta", dir);
    write_pkg_tree(dir[..], "48");

    // 15. `@V1` in the escaped layout.
    join2(proj, "m_esc.goose", p);
    assert(write_file(p[..], "import tmath from \"Acme/tiny-math@V1\";\nfn f(x: u64) -> u64 { return tmath::bump(x); }\n"));
    let io15, c15 = run_ext_case(proj, p[..], cache, "", out, diags);
    assert(io15 && c15);
    require_sub(out[..], "def K_VAL : UInt64 := 45", "escaped_ref_cache_ok");
    print("escaped_ref_cache_ok");

    // 16. A `.` before a reserved suffix is escaped too: `v1.lock` is
    // `v1~2elock`.
    join2(proj, "m_lock.goose", p);
    assert(write_file(p[..], "import tmath from \"Acme/tiny-math@v1.lock\";\nfn f(x: u64) -> u64 { return tmath::bump(x); }\n"));
    let io16, c16 = run_ext_case(proj, p[..], cache, "", out, diags);
    assert(io16 && c16);
    require_sub(out[..], "def K_VAL : UInt64 := 46", "escaped_lock_suffix_cache_ok");
    print("escaped_lock_suffix_cache_ok");

    // 17. With a checkout in both, the escaped layout's.
    join2(proj, "m_both.goose", p);
    assert(write_file(p[..], "import tmath from \"Acme/tiny-math@Beta\";\nfn f(x: u64) -> u64 { return tmath::bump(x); }\n"));
    let io17, c17 = run_ext_case(proj, p[..], cache, "", out, diags);
    assert(io17 && c17);
    require_sub(out[..], "def K_VAL : UInt64 := 47", "escaped_layout_first_ok");
    print("escaped_layout_first_ok");
}

// Where goose looks for an import (goose's ParseProgram, goose_spec.md
// §11.1), and nowhere else; goose v2026.6 rejects each of these programs
// with "cannot find the module" or the package's error.
fn check_goose_lookup(base: const u8[:]) {
    var root:  u8[>..] = [];
    var dir:   u8[>..] = [];
    var p:     u8[>..] = [];
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    mkdir_p(base, "extpkg_goose_lookup", root);

    // 11. `import a.b;` is `a/b.goose`: goose finds no `a/b/b.goose` or
    // `a/b/mod.goose`.
    mkdir_p(root[..], "a/b", dir);
    join2(dir[..], "b.goose", p);
    assert(write_file(p[..], "fn one() -> u64 { return 1; }\n"));
    join2(dir[..], "mod.goose", p);
    assert(write_file(p[..], "fn one() -> u64 { return 1; }\n"));
    join2(root[..], "m_ab.goose", p);
    assert(write_file(p[..], "import a.b;\nfn f() -> u64 { return one(); }\n"));
    let io11, c11 = run_ext_case(root[..], p[..], "", "", out, diags);
    assert(io11 && !c11);
    require_sub(diags[..], "imported module not found", "module_file_only_ok");
    require_sub(out[..], "call to unknown or stdlib fn one", "module_file_only_ok");
    print("module_file_only_ok");

    // 12. A package's entry is `<root>/<name>.goose`; goose looks in no
    // `<root>/<name>/`.
    mkdir_p(root[..], "dep/name", dir);
    join2(dir[..], "name.goose", p);
    assert(write_file(p[..], "namespace name;\nfn one() -> u64 { return 1; }\n"));
    join2(root[..], "m_pkg.goose", p);
    assert(write_file(p[..], "import name from \"./dep\";\nfn f() -> u64 { return name::one(); }\n"));
    let io12, c12 = run_ext_case(root[..], p[..], "", "", out, diags);
    assert(io12 && !c12);
    require_sub(diags[..], "imported module not found", "pkg_entry_in_root_only_ok");
    require_sub(out[..], "call to unknown or stdlib fn name::one", "pkg_entry_in_root_only_ok");
    print("pkg_entry_in_root_only_ok");

    // 13. An import is under the package root, not beside the importing
    // file or in its parent: goose does not find sub/y.goose from
    // sub/x.goose.
    mkdir_p(root[..], "sub", dir);
    join2(dir[..], "y.goose", p);
    assert(write_file(p[..], "fn two() -> u64 { return 2; }\n"));
    join2(dir[..], "x.goose", p);
    assert(write_file(p[..], "import y;\nfn one() -> u64 { return two() - 1; }\n"));
    join2(root[..], "m_sub.goose", p);
    assert(write_file(p[..], "import sub.x;\nfn f() -> u64 { return one(); }\n"));
    let io13, c13 = run_ext_case(root[..], p[..], "", "", out, diags);
    assert(io13 && !c13);
    require_sub(out[..], "call to unknown or stdlib fn two", "import_under_pkg_root_only_ok");
    print("import_under_pkg_root_only_ok");

    // 14. A path source is the package's root, with no fallback to the
    // importing package's.
    join2(root[..], "q.goose", p);
    assert(write_file(p[..], "namespace q;\nfn one() -> u64 { return 1; }\n"));
    join2(root[..], "m_path.goose", p);
    assert(write_file(p[..], "import q from \"./missing\";\nfn f() -> u64 { return q::one(); }\n"));
    let io14, c14 = run_ext_case(root[..], p[..], "", "", out, diags);
    assert(io14 && !c14);
    require_sub(diags[..], "imported module not found", "path_source_no_fallback_ok");
    require_sub(out[..], "call to unknown or stdlib fn q::one", "path_source_no_fallback_ok");
    print("path_source_no_fallback_ok");
}
