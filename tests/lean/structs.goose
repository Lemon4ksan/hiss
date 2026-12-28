// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: positional_lit_ok
// CHECK: positional_widen_ok
// CHECK: positional_pad_ok
// CHECK: positional_const_array_ok
// CHECK: rest_zero_fields_ok
// CHECK: rest_zero_kinds_ok
// CHECK: rest_all_defaulted_ok
// CHECK: rest_enum_zero_ok
// CHECK: rest_enum_default_skip_ok
// CHECK: field_default_nested_ok
// CHECK: field_default_nested_skip_ok
// CHECK: field_default_declared_ok
// CHECK: field_default_dropped_ok
// CHECK: field_default_unknown_ok
// CHECK: field_default_omit_skip_ok
// CHECK: field_default_value_skip_ok
// CHECK: field_default_rest_skip_ok
// CHECK: field_default_const_skip_ok
// CHECK: field_default_follow_ok
// CHECK: rename_unused_ok
// CHECK: rename_collision_ok
// CHECK: variant_type_skip_ok
// CHECK: variant_lit_ok
// CHECK: variant_lit_positional_ok
// CHECK: variant_lit_rest_ok
// CHECK: variant_lit_default_skip_ok
// CHECK: variant_pattern_ok
// CHECK: variant_binder_unused_ok
// CHECK: variant_binder_skip_ok
// CHECK: variant_local_skip_ok

import std;
import os;
import hiss from "../..";

fn has_sub(s: const u8[:], sub: const u8[:]) -> bool {
    guard sub.len <= s.len else { return false; }
    for i in s.len {
        let tail = s[i..];
        guard sub.len <= tail.len else { return false; }
        if tail[..sub.len] == sub {
            return true;
        }
    }
    return false;
}

fn check_emit(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("inline.goose", src, "", out, diags);
    if !clean {
        print(label, " skipped unexpectedly\n", diags[..], "\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
}

fn check_skip(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("inline.goose", src, "", out, diags);
    if clean {
        print(label, " translated unexpectedly\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
}

fn parent_dir(path: const u8[:], out: u8[>..]&) {
    out.clear();
    var last: i64 = -1;
    for i in path.len {
        if path[i] == '/' || path[i] == '\\' { last = i; }
    }
    if last >= 0 { out.append(path[..last]); } else { out.append("."); }
}

fn join_dir(dir: const u8[:], name: const u8[:], out: u8[>..]&) {
    out.clear();
    out.append(dir);
    out.append("/");
    out.append(name);
}

fn main() {
    // A positional literal names its values after the fields, in declaration order.
    check_emit(
        "struct Pair { a: i64, b: bool } fn make(x: i64) -> Pair { return Pair { x, true }; }",
        "return ({ a := x, b := true } : Pair)",
        "positional_lit_ok",
    );
    check_emit(
        "struct Wide { lo: i32, hi: i64, tag: u8 = 7 } fn widen(x: i32, y: u8) -> Wide { return Wide { x, y }; }",
        "return ({ lo := x, hi := (Hiss.cast y : Int64) } : Wide)",
        "positional_widen_ok",
    );
    // Pad fields are not structure fields and take no positional value.
    check_emit(
        "struct Padded { a: u8, pad 2, b: u16 } fn padded(a: u8, b: u16) -> Padded { return Padded { a, b }; }",
        "structure Padded where\n  a : UInt8\n  b : UInt16\n  deriving DecidableEq, Repr, Inhabited\n\ndef padded (a : UInt8) (b : UInt16) : Padded := Id.run do\n  return ({ a := a, b := b } : Padded)",
        "positional_pad_ok",
    );
    check_emit(
        "struct Pair { a: i64, b: bool } let LAYOUT: Pair[2] = [Pair { 1, false }, Pair { 2, true }]; fn second() -> i64 { return LAYOUT[1].a; }",
        "def LAYOUT : Array Pair := #[({ a := 1, b := false } : Pair), ({ a := 2, b := true } : Pair)]",
        "positional_const_array_ok",
    );
    // `..` gives each field without a declared default its type's default value.
    check_emit(
        "struct Reader { state: u8, err: i64, pos: i64 } fn reader() -> Reader { return Reader { state: 1, .. }; }",
        "return ({ state := 1, err := 0, pos := 0 } : Reader)",
        "rest_zero_fields_ok",
    );
    check_emit(
        "struct Inner { v: i64 = 5, w: u16 } struct Outer { inner: Inner, n: i64, buf: u8[4], ok: bool, xs: i64[3], name: u8[>..] } fn outer() -> Outer { return Outer { n: 2, .. }; }",
        "return ({ n := 2, inner := (default : Inner), buf := (Array.replicate 4 0), ok := false, xs := (Array.replicate 3 0), name := (#[] : Array UInt8) } : Outer)",
        "rest_zero_kinds_ok",
    );
    check_emit(
        "struct S { a: i64 = 1, b: bool = true } fn mk() -> S { return S { .. }; }",
        "return ({ } : S)",
        "rest_all_defaulted_ok",
    );
    // An enum's default value is its first variant; Lean's `default` of one
    // whose payload declares defaults would leave them out.
    check_emit(
        "enum Gear { Low, High } struct Car { gear: Gear, wheels: i64 = 4, n: i64 } fn car() -> Car { return Car { n: 1, .. }; }",
        "return ({ n := 1, gear := (default : Gear) } : Car)",
        "rest_enum_zero_ok",
    );
    check_skip(
        "enum Mode { Slow { gear: i64 = 3 }, Fast } struct Car { mode: Mode, wheels: i64 = 4 } fn car() -> Car { return Car { .. }; }",
        "-- hiss: skipped car: unsupported default value of Mode",
        "rest_enum_default_skip_ok",
    );

    // A field default Lean can evaluate in the structure stays there.
    check_emit(
        "let BASE: i64 = 10; enum Mode { Fast, Slow } struct Keep { a: i64 = BASE + 1, m: Mode = Mode.Slow, buf: u8[4] = [0; 4], n: i64 } fn keep() -> Keep { return Keep { n: 3 }; }",
        "structure Keep where\n  a : Int64 := BASE + 1\n  m : Mode := Mode.Slow\n  buf : Array UInt8 := (Array.replicate 4 (0))\n  n : Int64",
        "field_default_declared_ok",
    );
    // One it cannot (it aborts, reads an array constant or a struct constant)
    // is left out of the declaration; what does not leave its field out still translates.
    check_emit(
        "let BASE: i64 = 10; let D: i64 = 2; let TABLE: i64[3] = [4, 5, 6]; struct Point { x: i64 } let ORIGIN: Point = Point { x: 1 }; struct Drop { half: i64 = BASE / D, first: i64 = TABLE[0], o: Point = ORIGIN, n: i64 } fn sum(d: Drop) -> i64 { return d.half + d.first + d.o.x + d.n; }",
        "structure Drop where\n  half : Int64\n  first : Int64\n  o : Point\n  n : Int64\n  deriving DecidableEq, Repr, Inhabited\n\ndef TABLE : Array Int64 := #[4, 5, 6]\n\ndef ORIGIN : Point := ({ x := 1 } : Point)\n\ndef sum (d : Drop) : Int64",
        "field_default_dropped_ok",
    );
    check_emit(
        "import colors; struct Paint { color: i32 = RED, coats: i64 = 1, } fn coats(p: Paint) -> i64 { return p.coats; }",
        "structure Paint where\n  color : Int32\n  coats : Int64 := 1\n  deriving DecidableEq, Repr, Inhabited\n\ndef coats (p : Paint) : Int64",
        "field_default_unknown_ok",
    );
    // A literal that leaves such a field out, and a default value of its
    // struct, skip their function.
    check_skip(
        "import colors; struct Paint { color: i32 = RED, coats: i64 = 1, } fn mk() -> Paint { return Paint { coats: 2 }; }",
        "-- hiss: skipped mk: unsupported field default Paint.color",
        "field_default_omit_skip_ok",
    );
    check_skip(
        "let TABLE: i64[3] = [4, 5, 6]; struct Drop { first: i64 = TABLE[0], n: i64 } fn mk() -> Drop { return default<Drop>(); }",
        "-- hiss: skipped mk: unsupported default value of Drop",
        "field_default_value_skip_ok",
    );
    check_skip(
        "let TABLE: i64[3] = [4, 5, 6]; struct Drop { first: i64 = TABLE[0], n: i64 } struct Holder { d: Drop, k: i64 } fn mk() -> Holder { return Holder { k: 1, .. }; }",
        "-- hiss: skipped mk: unsupported default value of Drop",
        "field_default_rest_skip_ok",
    );
    check_skip(
        "let TABLE: i64[3] = [4, 5, 6]; struct Drop { first: i64 = TABLE[0], n: i64 } let DROPS: Drop[1] = [Drop { n: 1 }]; fn first_n() -> i64 { return DROPS[0].n; }",
        "-- hiss: skipped first_n: unsupported constant DROPS: initializer: field default Drop.first",
        "field_default_const_skip_ok",
    );
    // A struct literal in a default leaves out a default the structure cannot declare.
    check_emit(
        "let TABLE: i64[3] = [4, 5, 6]; struct Inner { first: i64 = TABLE[0], n: i64 = 1 } struct Outer { inner: Inner = Inner { .. }, k: i64 } fn k_of(o: Outer) -> i64 { return o.k; }",
        "structure Outer where\n  inner : Inner\n  k : Int64\n",
        "field_default_nested_ok",
    );
    check_skip(
        "let TABLE: i64[3] = [4, 5, 6]; struct Inner { first: i64 = TABLE[0], n: i64 = 1 } struct Outer { inner: Inner = Inner { .. }, k: i64 } fn mk() -> Outer { return Outer { k: 1 }; }",
        "-- hiss: skipped mk: unsupported field default Outer.inner",
        "field_default_nested_skip_ok",
    );

    // A default that calls another module's function, following imports.
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); } else { pfx.append("."); }
    var dir: u8[>..] = [];
    parent_dir(pfx[..], dir);
    var p_keys: u8[>..] = [];
    var p_main: u8[>..] = [];
    join_dir(dir[..], "fdkeys.goose", p_keys);
    join_dir(dir[..], "fdmain.goose", p_main);
    assert(write_file(p_keys[..], "namespace keys;\nstruct Key { n: i64 }\nfn empty() -> Key { return Key { n: 0 }; }\n"));
    assert(write_file(p_main[..], "import fdkeys;\nstruct Client { key: keys::Key = keys::empty(), id: i64 = 7 }\nfn id_of(c: const Client&) -> i64 { return c.id; }\n"));
    var opts = hiss::default_emit_options();
    opts.follow_imports = true;
    opts.root_dir.clear();
    for b in dir { opts.root_dir.push(b); }
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let io_ok, clean = hiss::lean_of_file_opts(p_main[..], opts, out, diags);
    if !io_ok || !clean || !has_sub(out[..], "structure Client where\n  key : Key\n  id : Int64 := 7") || !has_sub(out[..], "def id_of (c : Client) : Int64") {
        print("field_default_follow_ok failed\n", diags[..], "\n", out[..]);
        exit(1);
    }
    print("field_default_follow_ok");

    // A struct of another file of the namespace names its field type as the
    // declaration does; following imports, a type nothing uses is not
    // declared, and one of the same name elsewhere renames both alike.
    var p_h:  u8[>..] = [];
    var p_hc: u8[>..] = [];
    var p_m:  u8[>..] = [];
    join_dir(dir[..], "rnh.goose", p_h);
    join_dir(dir[..], "rnhc.goose", p_hc);
    join_dir(dir[..], "rnm.goose", p_m);
    assert(write_file(p_h[..], "namespace h;\nstruct Span { pos: i64, end: i64 }\n"));
    assert(write_file(p_hc[..], "namespace h;\nimport rnh;\nstruct Resp { body: Span, code: i64 }\nfn body_len(r: const Resp&) -> i64 { return r.body.end - r.body.pos; }\n"));
    assert(write_file(p_m[..], "namespace m;\nstruct Span { x: i64 }\n"));
    join_dir(dir[..], "rnmain.goose", p_main);
    assert(write_file(p_main[..], "import rnm;\nimport rnhc;\nfn size(r: const h::Resp&) -> i64 { return h::body_len(r); }\n"));
    let io2, clean2 = hiss::lean_of_file_opts(p_main[..], opts, out, diags);
    if !io2 || !clean2 || !has_sub(out[..], "structure Span where") || !has_sub(out[..], "structure Resp where\n  body : Span\n") || has_sub(out[..], "m__Span") {
        print("rename_unused_ok failed\n", diags[..], "\n", out[..]);
        exit(1);
    }
    print("rename_unused_ok");
    join_dir(dir[..], "rnmain2.goose", p_main);
    assert(write_file(p_main[..], "import rnm;\nimport rnhc;\nfn size(r: const h::Resp&) -> i64 { return h::body_len(r); }\nfn mx(s: m::Span) -> i64 { let d = default<m::Span>(); return s.x + d.x; }\n"));
    let io3, clean3 = hiss::lean_of_file_opts(p_main[..], opts, out, diags);
    if !io3 || !clean3 || !has_sub(out[..], "structure Resp where\n  body : h__Span\n") || !has_sub(out[..], "def mx (s : m__Span) : Int64") || !has_sub(out[..], "let d := (default : m__Span)") {
        print("rename_collision_ok failed\n", diags[..], "\n", out[..]);
        exit(1);
    }
    print("rename_collision_ok");

    // A variant type (`Shape.Circle`) has no Lean type: a function that names
    // one, or binds a payload it uses, is skipped. A variant literal is its
    // constructor applied to the fields; a pattern matches a payload with `..`.
    check_skip(
        "enum Shape { Circle { r: i64 }, Dot } fn circle(r: i64) -> Shape.Circle { return Shape.Circle { r: r }; } fn radius(c: Shape.Circle) -> i64 { return c.r; }",
        "-- hiss: skipped circle: ",
        "variant_type_skip_ok",
    );
    check_emit(
        "enum Shape { Circle { r: i64 }, Dot } fn mk(r: i64) -> Shape { return Shape.Circle { r: r }; }",
        "return (Shape.Circle (r := r))",
        "variant_lit_ok",
    );
    check_emit(
        "enum Shape { Circle { r: i64 }, Rect { w: i64, h: i64 }, Dot } fn mk(w: i32) -> Shape { return Shape.Rect { w, 2 }; }",
        "return (Shape.Rect (w := (Hiss.cast w : Int64)) (h := 2))",
        "variant_lit_positional_ok",
    );
    check_emit(
        "enum Shape { Circle { r: i64 }, Dot } fn mk() -> Shape { return Shape.Circle { .. }; }",
        "return (Shape.Circle (r := 0))",
        "variant_lit_rest_ok",
    );
    check_skip(
        "enum Shape { Circle { r: i64 }, Rect { w: i64, h: i64 = 5 }, Dot } fn mk() -> Shape { return Shape.Rect { w: 1 }; }",
        "-- hiss: skipped mk: unsupported field default Shape.Rect.h",
        "variant_lit_default_skip_ok",
    );
    check_emit(
        "enum Shape { Circle { r: i64 }, Rect { w: i64, h: i64 }, Dot } fn kind(s: Shape) -> i64 { return match s { Circle, Rect => 1, Dot => 3 }; }",
        "  | Shape.Circle .. | Shape.Rect .. => 1\n  | Shape.Dot => 3)",
        "variant_pattern_ok",
    );
    check_emit(
        "enum Shape { Circle { r: i64 }, Dot } fn kind(s: Shape) -> i64 { return match s { Circle c => 1, Dot => 3 }; }",
        "  | Shape.Circle .. => 1",
        "variant_binder_unused_ok",
    );
    check_skip(
        "enum Shape { Circle { r: i64 }, Dot } fn rad(s: Shape) -> i64 { return match s { Circle c => c.r, Dot => 0 }; }",
        "-- hiss: skipped rad: unsupported variant payload binder c",
        "variant_binder_skip_ok",
    );
    check_skip(
        "enum Shape { Circle { r: i64 }, Dot } fn local_variant() -> i64 { let c = Shape.Circle { r: 4 }; return c.r; }",
        "-- hiss: skipped local_variant: ",
        "variant_local_skip_ok",
    );
}
