// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: pattern_params 2833
// CHECK: pattern_binders 2398
// CHECK: output_params 820 3
// CHECK: shape_code 3 2
// CHECK: temp_locals 7 11
// CHECK: decls 21 1 5

// Goose names that Lean or hiss's own output gives a meaning to, written
// primed (`max'`); translated to lean/HissTests/Gen/Names.lean, which Lean
// must accept and compute as goose run does.

fn pair(n: i64) -> i64, bool { return n * 2, n > 0; }

// Every name of LEAN_PATTERN_NAMES (emit/lean_fmt.goose), which a Lean
// pattern reads as a constructor or as two declarations: as parameters
// (HissTests/NamesProps.lean checks that they cover what the toolchain reads
// so), and as destructuring binders.
fn pattern_params(
    cast:    i64,
    get:     i64,
    isFalse: i64,
    isTrue:  i64,
    max:     i64,
    min:     i64,
    none:    i64,
    rfl:     i64,
    set:     i64,
    some:    i64,
) -> i64 {
    return cast + 2 * get + 3 * isFalse + 5 * isTrue + 7 * max + 11 * min + 13 * none + 17 * rfl
        + 19 * set + 23 * some * 10;
}

fn pattern_binders(n: i64) -> i64 {
    let cast, a = pair(n);
    let get, b = pair(cast);
    let isFalse, c = pair(get + 1);
    let isTrue, d = pair(isFalse - 3);
    let max, e = pair(isTrue);
    let min, f = pair(max - 50);
    let none, g = pair(min + 7);
    let rfl, h = pair(none);
    let set, i = pair(rfl - 100);
    let some, j = pair(set + 1);
    if a && b && c && d && e && f && g && h && i && j {
        return cast + get + isFalse + isTrue + max + min + none + rfl + set + some;
    }
    return -1;
}

// Every name of HISS_OUTPUT_NAMES, and one of hiss's temporaries, as a
// parameter: before parameters whose types hiss writes with some of them
// (`Array UInt8`, `Int64`, `Bool`), in a function written with `Id.run`.
fn output_params(
    Abort:       i64,
    Array:       i64,
    BEq:         i64,
    Bool:        i64,
    ByteArray:   i64,
    DecidableEq: i64,
    ExceptT:     i64,
    Float:       i64,
    Float32:     i64,
    Hiss:        i64,
    IO:          i64,
    Id:          i64,
    Inhabited:   i64,
    Int16:       i64,
    Int32:       i64,
    Int64:       i64,
    Int8:        i64,
    MonadLift:   i64,
    Option:      i64,
    Repr:        i64,
    Res:         i64,
    String:      i64,
    UInt16:      i64,
    UInt32:      i64,
    UInt64:      i64,
    UInt8:       i64,
    Unit:        i64,
    _e:          i64,
    _ioFmtBytes: i64,
    _ioRes:      i64,
    _m:          i64,
    _v:          i64,
    decide:      i64,
    default:     i64,
    id:          i64,
    pure:        i64,
    reprStr:     i64,
    throw:       i64,
    toString:    i64,
    _h0:         i64,
    s:           const u8[:],
    flag:        bool,
) -> i64, i64 {
    let all = Abort + Array + BEq + Bool + ByteArray + DecidableEq + ExceptT + Float + Float32 + Hiss
        + IO + Id + Inhabited + Int16 + Int32 + Int64 + Int8 + MonadLift + Option + Repr + Res
        + String + UInt16 + UInt32 + UInt64 + UInt8 + Unit + _e + _ioFmtBytes + _ioRes + _m + _v
        + decide + default + id + pure + reprStr + throw + toString + _h0;
    return all, if flag { s.len } else { 0 };
}

enum Shape { Circle { r: i64 }, Dot }

// A match arm's binder.
fn shape_code(sh: Shape) -> i64 {
    match sh {
        Circle none => { return 3; },
        Dot => { return 2; },
    }
}

fn may(x: i64) -> i64 {
    if x == 0 { abort("zero"); }
    return x;
}

// Locals named as hiss's temporaries, beside the ones it binds: a match's
// scrutinee (`let _m := x + 1`) and a lowered call's result.
fn temp_locals(x: i64) -> i64, i64 {
    let _m: i64 = 7;
    let r = match x + 1 { 1 => _m, _ => 0 };
    let _h0: i64 = 5;
    var _h1: i64 = 0;
    var ok = false;
    _h1, ok = pair(may(x + 3));
    if ok { return r, _h0 + _h1 - 2 * x; }
    return r, 0;
}

// Declarations named as hiss's output names: every `pure ()` and `Unit`
// of the module after them, the fields after `Int64`, `Array`, `default`
// and `none`, and the derived instances of a struct named Repr.
fn pure(x: i64) -> i64 { return x + 1; }

let Unit: i64 = 5;

struct Repr {
    Int64:   i64,
    Array:   i64,
    default: i64   = 3,
    none:    i64   = 4,
    b:       u8[4] = [1, 2, 3, 4],
    c:       i64   = 9,
}

fn decl_sum(x: i64) -> i64 {
    let r = Repr { Int64: x, Array: 2, .. };
    return pure(r.Int64) + Unit + r.default + r.none + r.c - r.Array;
}

fn push_one(b: u8[>..]&) {
    b.push(1);
}

fn main() {
    print("pattern_params ", pattern_params(1, 2, 3, 4, 5, 6, 7, 8, 9, 10));
    print("pattern_binders ", pattern_binders(3));
    let all, len = output_params(
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
        26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, "abc", true,
    );
    print("output_params ", all, " ", len);
    print("shape_code ", shape_code(Shape.Circle { r: 1 }), " ", shape_code(Shape.Dot));
    let r, t = temp_locals(0);
    print("temp_locals ", r, " ", t);
    var b: u8[>..] = [];
    push_one(b);
    print("decls ", decl_sum(1), " ", b.len, " ", Unit);
}
