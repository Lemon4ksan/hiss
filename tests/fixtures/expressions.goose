// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: tail 98 0 true 121 0
// CHECK: index 65 9 3
// CHECK: copy 34 15
// CHECK: array 8 1 0 true 4
// CHECK: lowered 122 0 99 7 124
// CHECK: literals 122 0 122 0 false 9 1
// CHECK: float 1.0 -2 44 -8446744073709551616 0 1.5 1.2 0.5 16777216.0 -1.0 0.0625
// CHECK: named 9 7 1 2 0 1 2 3 7.5
// CHECK: overloads 4.0 3264 16 0.75 64

// Expressions, literals and casts; translated to lean/HissTests/Gen/Expressions.lean.
fn second(m: const u8[:]) -> u8 { return m[1]; }

// A function whose body ends in an `if`: its condition and branches are typed.
fn second_or_zero(m: const u8[:]) -> u8 { if m.len >= 2 { second(m) } else { 0 } }

fn tail_wraps(c: bool) -> bool {
    if c {
        var x = -1;
        x = x * 4611686018427387904;
        x * 4 == 0
    } else {
        false
    }
}

fn tail_index(s: const u8[:], i: u32) -> u8 {
    if i < 3 { s[i] } else { 0 }
}

// An index, a slice bound or a count of an unsigned type, as it is; above
// i64.max it is out of bounds (`far` aborts).
fn hex_digit(v: u64) -> u8 {
    let digits = "0123456789ABCDEF";
    let d = v & 15;
    return digits[d];
}

fn put_at(b: u8[>..]&, i: u64, v: u8) { b[i] = v; }

fn mid_len(s: const u8[:], lo: u64, hi: u32) -> i64 {
    let t = s[lo..hi];
    return t.len;
}

fn far(s: const u8[:]) -> u8 {
    let i: u64 = 18446744073709551615;
    return s[i];
}

struct Pt { x: i64, y: u8 }

// `copy` is the value it copies; later writes to the source leave it alone.
fn copies(s: const u8[:]) -> i64 {
    var b: u8[>..] = [];
    b.append(s);
    let c = copy(b);
    b.push(1);
    return c.len * 10 + b.len;
}

fn moved(p: Pt) -> i64 {
    var q = copy(p);
    q.x = 5;
    return p.x * 10 + q.x;
}

// An array literal no destination types is an array of its elements' type:
// i64 for untyped integer constants (a u64 above i64.max), strings, structs.
let NAMES = ["from", "to", "cc"];
let WIDE = [18446744073709551615, 1];
let PTS = [Pt { x: 1, y: 2 }, Pt { x: 3, y: 4 }];

fn first_even() -> i64 {
    for a in [3, 5, 8, 9] {
        if a % 2 == 0 { return a; }
    }
    return -1;
}

fn count_known(s: const u8[:]) -> i64 {
    var n: i64 = 0;
    for name in NAMES {
        if name == s { n++; }
    }
    return n;
}

fn wide_sum() -> u64 {
    var t: u64 = 0;
    for x in WIDE { t = t + x; }
    return t;
}

// -1 * 2^62 * 4 wraps to 0: the elements are i64s, not unbounded integers.
fn lit_wraps() -> bool {
    let xs = [-1, 4611686018427387904, 4];
    var p: i64 = 1;
    for x in xs { p = p * x; }
    return p == 0;
}

fn pt_sum() -> i64 {
    var t: i64 = 0;
    for p in PTS { t += p.x; }
    return t;
}

struct Out { n: i64, b: u8 }
struct Wrap { o: Out, k: i64 }

// An aborting operand of an `if` inside a struct or array literal is lowered
// before the literal, in field order; the branch not taken is not evaluated.
fn pick(s: const u8[:], ok: bool) -> Out {
    return Out { n: 1, b: if ok { s[0] } else { 0 } };
}

fn pick_two(s: const u8[:], c: bool) -> Out {
    return Out { n: if c { s[0] } else { 7 }, b: if c { s[2] } else { 1 } };
}

fn wrapped(s: const u8[:], ok: bool) -> u8 {
    let w = Wrap { o: Out { n: 1, b: if ok { s[0] } else { 0 } }, k: 2 };
    let xs = [if ok { w.o.b } else { s[1] }, 2];
    return xs[0] + xs[1];
}

struct Rest { a: u8, b: i64, c: bool }
enum Shape { Circle { r: i64 }, Dot }

// The same in a positional literal, a `..` literal (the fields it leaves
// out at their defaults) and a variant literal.
fn pick_pos(s: const u8[:], ok: bool) -> Out { return Out { 1, if ok { s[0] } else { 0 } }; }

fn pick_rest(s: const u8[:], ok: bool) -> Rest { return Rest { a: if ok { s[0] } else { 9 }, .. }; }

fn circle(s: const u8[:], ok: bool) -> Shape { return Shape.Circle { r: if ok { s[0] } else { 1 } }; }

fn is_circle(sh: Shape) -> i64 { return match sh { Circle c => 1, Dot => 0, }; }

// Integers meeting floats, float-to-integer casts (truncate, then wrap; NaN
// and the infinities give 0), floats from literals at f32, float `/` and `%`.
let QUARTER = 0.25;

fn ratio(n: i64) -> f64 { return 0.5 * ((n - 4) / 36.0); }

fn whole(f: f64) -> i64 { return f as! i64; }

fn wrap_u8(f: f64) -> u8 { return f as! u8; }

fn edges(z: f64) -> i64 {
    let nan = z / z;
    let inf = 1.0 / z;
    return (nan as! i64) + (inf as! i64) + ((0.0 - inf) as! i64);
}

fn half32(n: i64) -> f32 { return n * 0.5; }

fn mix32(x: f32, n: i32) -> f32 { return x * 0.1 + n; }

fn quarter32(x: f32) -> f32 { return x * QUARTER; }

fn near32(n: i64) -> f32 { return n; }

fn fmod_neg(a: f64, b: f64) -> f64 { return a % b; }

fn halve(n: i64) -> f64 {
    var t: f64 = 0.0;
    for i in n {
        t += i;
        t /= 2.0;
    }
    t %= 0.75;
    return t;
}

// A named constant adapts to the type of its use: an 8-bit add that wraps,
// a negative constant at i32, `~c` at the width of the value it is matched
// against, an integer constant at f64.
let SZ = 15;
let NEG = -3;
let ALL = ~0;
let F_ROAD = 4;
let NOT_ROAD = ~F_ROAD;

fn add_sz(b: u8) -> u8 { return b + SZ; }

fn add_neg(b: i32) -> i32 { return b + NEG; }

fn road8(x: u8) -> i64 { match x { ALL => 1, NOT_ROAD => 2, _ => 0 } }

fn roadi8(x: i8) -> i64 { match x { ALL => 1, NOT_ROAD => 2, -NOT_ROAD => 3, _ => 0 } }

fn scaled(x: f64) -> f64 { return x * SZ; }

// Same-arity overloads at f64 and f32, i64 and i32: each call is typed
// against the overload its arguments' types pick, and its result widens
// where it meets a wider operand.
fn halved(x: f64) -> f64 { return x * 0.5; }
fn halved(x: f32) -> f32 { return x * 0.5; }
fn width_of(x: f64) -> i64 { return 64; }
fn width_of(x: f32) -> i64 { return 32; }
fn doubled(x: i64) -> i64 { return x * 2; }
fn doubled(x: i32) -> i32 { return x * 2; }

fn halves(a: f32, b: f64) -> f64 { return halved(a) + halved(b); }

fn widths(a: f32, b: f64) -> i64 { return width_of(a) * 100 + width_of(b); }

fn doubles(a: i32, b: i64) -> i64 { return doubled(a) + doubled(b); }

fn halved_lit(a: f32) -> f32 { return halved(a * 0.5); }

// A float literal calls the f64 overload, as Goose does, whichever comes first.
fn bits_of(x: f32) -> i64 { return 32; }
fn bits_of(x: f64) -> i64 { return 64; }

fn literal_bits() -> i64 { return bits_of(0.5); }

fn main() {
    print("tail ", second_or_zero("ab"), " ", second_or_zero("a"), " ", tail_wraps(true), " ", tail_index("xyz", 1), " ", tail_index("xyz", 7));
    var b: u8[>..] = [1, 2, 3];
    put_at(b, 1, 9);
    print("index ", hex_digit(26), " ", b[1], " ", mid_len("abcdef", 1, 4));
    print("copy ", copies("abc"), " ", moved(Pt { x: 1, y: 2 }));
    print("array ", first_even(), " ", count_known("to"), " ", wide_sum(), " ", lit_wraps(), " ", pt_sum());
    print("lowered ", pick("z", true).b, " ", pick("", false).b, " ", pick_two("abc", true).b, " ", pick_two("", false).n, " ", wrapped("z", true));
    print("literals ", pick_pos("z", true).b, " ", pick_pos("", false).b, " ", pick_rest("z", true).a, " ", pick_rest("z", true).b, " ", pick_rest("z", true).c, " ", pick_rest("", false).a, " ", is_circle(circle("", false)));
    print("float ", ratio(76), " ", whole(-2.9), " ", wrap_u8(300.7), " ", whole(1e19), " ", edges(0.0), " ", half32(3), " ", mix32(2.0, 1), " ", quarter32(2.0), " ", near32(16777217), " ", fmod_neg(-7.0, 3.0), " ", halve(5));
    print("named ", add_sz(250), " ", add_neg(10), " ", road8(255), " ", road8(251), " ", road8(3), " ", roadi8(-1), " ", roadi8(-5), " ", roadi8(5), " ", scaled(0.5));
    print("overloads ", halves(3.0, 5.0), " ", widths(1.0, 2.0), " ", doubles(3, 5), " ", halved_lit(3.0), " ", literal_bits());
}
