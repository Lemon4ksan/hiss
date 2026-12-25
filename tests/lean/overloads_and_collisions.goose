// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: cross_ns_u32_ok
// CHECK: cross_ns_u64_ok
// CHECK: cross_ns_bad_ty_skip_ok
// CHECK: cross_ns_wrong_ns_msg_ok
// CHECK: const_struct_ns_collision_ok
// CHECK: chunked_const_ns_collision_ok
// CHECK: enum_ns_collision_ok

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

fn join_dir(dir: const u8[:], name: const u8[:], out: u8[>..]&) {
    out.clear();
    out.append(dir);
    out.append("/");
    out.append(name);
}

fn run_case(dir: const u8[:], path: const u8[:], out: u8[>..]&, diags: u8[>..]&) -> bool, bool {
    var opts = hiss::default_emit_options();
    opts.follow_imports = true;
    opts.root_dir.clear();
    for b in dir { opts.root_dir.push(b); }
    return hiss::lean_of_file_opts(path, opts, out, diags);
}

fn main() {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); }
    else { pfx.append("."); }
    var dir: u8[>..] = [];
    parent_dir(pfx[..], dir);

    var p_a:   u8[>..] = [];
    var p_b:   u8[>..] = [];
    var p_m:   u8[>..] = [];
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];

    // 1. Cross-namespace mangle_types overload resolution.
    join_dir(dir[..], "ovl_a.goose", p_a);
    assert(write_file(p_a[..], "namespace ns_a;\nfn f(x: u32) -> i64 { return 1; }\nfn f(x: u64) -> i64 { return 2; }\n"));

    join_dir(dir[..], "ovl_u32.goose", p_m);
    assert(write_file(p_m[..], "import ovl_a;\nfn call_u32(x: u32) -> i64 { return f(x); }\n"));
    let io1, clean1 = run_case(dir[..], p_m[..], out, diags);
    assert(io1 && clean1);
    require_sub(out[..], "def f__u32", "cross_ns_u32_ok");
    require_sub(out[..], "return f__u32 x", "cross_ns_u32_ok");
    print("cross_ns_u32_ok");

    join_dir(dir[..], "ovl_u64.goose", p_m);
    assert(write_file(p_m[..], "import ovl_a;\nfn call_u64(x: u64) -> i64 { return f(x); }\n"));
    let io2, clean2 = run_case(dir[..], p_m[..], out, diags);
    assert(io2 && clean2);
    require_sub(out[..], "def f__u64", "cross_ns_u64_ok");
    require_sub(out[..], "return f__u64 x", "cross_ns_u64_ok");
    print("cross_ns_u64_ok");

    join_dir(dir[..], "ovl_bad.goose", p_m);
    assert(write_file(p_m[..], "import ovl_a;\nfn call_bad(x: i32) -> i64 { return f(x); }\n"));
    let io3, clean3 = run_case(dir[..], p_m[..], out, diags);
    assert(io3 && !clean3);
    require_sub(out[..], "skipped call_bad: unsupported overload the argument types do not pick: f", "cross_ns_bad_ty_skip_ok");
    print("cross_ns_bad_ty_skip_ok");

    // 2. Qualified call to missing ns_b::f must NOT blame ns_a's overload.
    join_dir(dir[..], "ovl_other_ns.goose", p_m);
    assert(write_file(p_m[..], "import ovl_a;\nfn call_other(x: i32) -> i64 { return ns_b::f(x); }\n"));
    let io4, clean4 = run_case(dir[..], p_m[..], out, diags);
    assert(io4 && !clean4);
    require_not_sub(out[..], "overload the argument types do not pick", "cross_ns_wrong_ns_msg_ok");
    print("cross_ns_wrong_ns_msg_ok");

    // 3. Colliding const and struct symbols across namespaces.
    join_dir(dir[..], "ca.goose", p_a);
    join_dir(dir[..], "cb.goose", p_b);
    join_dir(dir[..], "cm.goose", p_m);
    assert(write_file(p_a[..], "namespace ns_a;\nstruct Cfg { v: i64 = 0, }\nlet K: i64 = 10;\nfn use_a(p: Cfg) -> Cfg { let c = Cfg { v: K + p.v }; return c; }\n"));
    assert(write_file(p_b[..], "namespace ns_b;\nstruct Cfg { v: i64 = 0, }\nlet K: i64 = 20;\nfn use_b(p: Cfg) -> Cfg { let c = Cfg { v: K + p.v }; return c; }\n"));
    assert(write_file(p_m[..], "import ca;\nimport cb;\nfn both() -> i64 { let a = ns_a::Cfg { v: ns_a::K }; let b = ns_b::Cfg { v: ns_b::K }; return ns_a::use_a(a).v + ns_b::use_b(b).v; }\n"));
    let io5, clean5 = run_case(dir[..], p_m[..], out, diags);
    assert(io5 && clean5);
    require_sub(out[..], "def use_a (p : ns_a__Cfg) : ns_a__Cfg", "const_struct_ns_collision_ok");
    require_sub(out[..], "def use_b (p : ns_b__Cfg) : ns_b__Cfg", "const_struct_ns_collision_ok");
    require_sub(out[..], "v := ns_a__K + p.v } : ns_a__Cfg", "const_struct_ns_collision_ok");
    require_sub(out[..], "v := ns_b__K + p.v } : ns_b__Cfg", "const_struct_ns_collision_ok");
    require_sub(out[..], "let a := ({ v := ns_a__K } : ns_a__Cfg)", "const_struct_ns_collision_ok");
    require_sub(out[..], "let b := ({ v := ns_b__K } : ns_b__Cfg)", "const_struct_ns_collision_ok");
    print("const_struct_ns_collision_ok");

    // 4. Colliding chunked array constants (> 256 elements) across namespaces.
    var ba: u8[>..] = [];
    var bb: u8[>..] = [];
    ba.append("namespace ns_a;\nlet BIG: u32[260] = [");
    bb.append("namespace ns_b;\nlet BIG: u32[260] = [");
    for i in 260 {
        ba.append("1, ");
        bb.append("2, ");
    }
    ba.append("];\nfn ga(i: i64) -> u32 { return BIG[i]; }\n");
    bb.append("];\nfn gb(i: i64) -> u32 { return BIG[i]; }\n");
    join_dir(dir[..], "ba.goose", p_a);
    join_dir(dir[..], "bb.goose", p_b);
    join_dir(dir[..], "bm.goose", p_m);
    assert(write_file(p_a[..], ba[..]));
    assert(write_file(p_b[..], bb[..]));
    assert(write_file(p_m[..], "import ba;\nimport bb;\nfn g(i: i64) -> u32 { return ns_a::ga(i) + ns_b::gb(i); }\n"));
    let io6, clean6 = run_case(dir[..], p_m[..], out, diags);
    assert(io6 && clean6);
    require_sub(out[..], "def ns_a__BIG : Array UInt32 := (#[ns_a__BIG_c0, ns_a__BIG_c1]", "chunked_const_ns_collision_ok");
    require_sub(out[..], "def ns_b__BIG : Array UInt32 := (#[ns_b__BIG_c0, ns_b__BIG_c1]", "chunked_const_ns_collision_ok");
    require_sub(out[..], "Hiss.get ns_a__BIG i", "chunked_const_ns_collision_ok");
    require_sub(out[..], "Hiss.get ns_b__BIG i", "chunked_const_ns_collision_ok");
    print("chunked_const_ns_collision_ok");

    // 5. Colliding enum types across namespaces.
    join_dir(dir[..], "ea.goose", p_a);
    join_dir(dir[..], "eb.goose", p_b);
    join_dir(dir[..], "em.goose", p_m);
    assert(write_file(p_a[..], "namespace ns_a;\nenum Mode { Fast, Slow }\nfn is_fast_a(m: Mode) -> bool { return m == Mode.Fast; }\n"));
    assert(write_file(p_b[..], "namespace ns_b;\nenum Mode { Fast, Slow }\nfn is_fast_b(m: Mode) -> bool { return m == Mode.Fast; }\n"));
    assert(write_file(p_m[..], "import ea;\nimport eb;\nfn any_fast(a: ns_a::Mode, b: ns_b::Mode) -> bool { return ns_a::is_fast_a(a) || ns_b::is_fast_b(b); }\n"));
    let io7, clean7 = run_case(dir[..], p_m[..], out, diags);
    assert(io7 && clean7);
    require_sub(out[..], "def is_fast_a (m : ns_a__Mode) : Bool", "enum_ns_collision_ok");
    require_sub(out[..], "def is_fast_b (m : ns_b__Mode) : Bool", "enum_ns_collision_ok");
    require_sub(out[..], "ns_a__Mode.Fast", "enum_ns_collision_ok");
    require_sub(out[..], "ns_b__Mode.Fast", "enum_ns_collision_ok");
    print("enum_ns_collision_ok");
}
