// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: apart 97345 102345 97345 973 916 25 4567
// CHECK: overlapping 99345 99345 99345 99345 9239 9239 99345 100345 99345 99347 9 94345

// Goose has no exclusivity rule (goose_spec.md §9.1): where a callee writes
// one argument, another argument viewing the same storage reads the write.
// hiss passes each argument as a value of its own, so a call that may hand a
// callee writing one argument another reaching the same storage skips the
// function; what is apart is translated, a whole slice `a[..]` given to a
// mutable slice parameter as `a`. The overlapping calls below are skipped,
// what goose run prints for them being what a value translation misses.
// Translated to lean/HissTests/Gen/OverlappingSlices.lean.

struct P { data: u8[5], other: u8[5] }
struct Buf { data: u8[:] }
struct Tok { text: const u8[:], n: i64 }
struct V { s: const u8[:] }

fn put(dst: u8[:], src: const u8[:]) {
    dst[0] = 9;
    dst[1] = src[0];
}

fn two(a: u8[:], b: u8[:]) {
    a[0] = 9;
    b[1] = a[0] + 1;
}

fn grow(xs: u8[>..]&, ys: const u8[:]) {
    xs[0] = 9;
    xs.push(ys[0]);
}

fn fp(p: P&, src: const u8[:]) {
    p.data[0] = 9;
    p.data[1] = src[0];
}

fn wr(b: Buf&, a: u8[:]) {
    b.data[0] = 9;
    a[1] = b.data[0] + 1;
}

fn add_tok(out: Tok[>..]&, src: const u8[:]) {
    out.push(Tok { text: src[..1], n: src.len });
}

fn split(xs: const u8[:]) -> const u8[:], i64 {
    return xs[0..2], 2;
}

fn store_tok(out: Tok[>..]&, src: const u8[:]) {
    out.push(Tok { text: src, n: 0 });
}

fn first_after_write(out: Tok[>..]&, dst: u8[:]) -> u8 {
    dst[0] = 9;
    return out[0].text[0];
}

fn rest(out: u8[>..]&, src: const u8[:]) -> const u8[:] {
    out.push(src[0]);
    return src[1..];
}

fn digits(xs: const u8[:]) -> i64 {
    var r: i64 = 0;
    for x in xs { r = r * 10 + x; }
    return r;
}

// Apart: translated.

fn other_array() -> i64 {
    var buf:   u8[5] = [1, 2, 3, 4, 5];
    var other: u8[2] = [7, 8];
    put(buf, other);
    return digits(buf);
}

fn pass_on(a: u8[:], b: u8[:]) {
    two(a, b);
}

fn caller_params() -> i64 {
    var buf: u8[5] = [1, 2, 3, 4, 5];
    var c:   u8[5] = [0, 0, 0, 0, 0];
    pass_on(buf, c);
    return digits(buf) + digits(c);
}

fn whole_slice() -> i64 {
    var buf:   u8[5] = [1, 2, 3, 4, 5];
    var other: u8[2] = [7, 8];
    put(buf[..], other);
    return digits(buf);
}

fn whole_growable() -> i64 {
    var b:     u8[>..] = [1, 2, 3];
    var other: u8[2]   = [7, 8];
    put(b[..], other[..]);
    return digits(b);
}

fn whole_param(a: u8[:], o: const u8[:]) -> i64 {
    put(a[..], o);
    return digits(a);
}

// A write through `out` reaches no `const` slice it holds.
fn const_holder() -> i64 {
    var text: u8[4]    = [4, 5, 6, 7];
    var out:  Tok[>..] = [];
    out.push(Tok { text: text[..1], n: 0 });
    add_tok(out, text[1..]);
    return out.len * 10 + out[1].text[0];
}

// The slice `rest` returns views no buffer it writes.
fn slice_result() -> i64 {
    var out: u8[>..] = [];
    let text: u8[4] = [4, 5, 6, 7];
    var s: const u8[:] = text;
    s = rest(out, s);
    s = rest(out, s);
    return digits(out) * 100 + digits(s);
}

// Overlapping: skipped.

fn annotated() -> i64 {
    var buf: u8[5] = [1, 2, 3, 4, 5];
    let s: const u8[:] = buf;
    put(buf, s);
    return digits(buf);
}

fn rebound() -> i64 {
    var buf:   u8[5]       = [1, 2, 3, 4, 5];
    var other: u8[2]       = [7, 7];
    var s:     const u8[:] = other;
    s = buf[0..4];
    put(buf, s);
    return digits(buf);
}

fn put_own(a: u8[:]) {
    let s: const u8[:] = a;
    put(a, s);
}

fn param_slice() -> i64 {
    var buf: u8[5] = [1, 2, 3, 4, 5];
    put_own(buf);
    return digits(buf);
}

fn field_view() -> i64 {
    var p = P { data: [1, 2, 3, 4, 5], other: [6, 7, 8, 9, 0] };
    let d: const u8[:] = p.data;
    fp(p, d);
    return digits(p.data);
}

fn growable_view() -> i64 {
    var b: u8[>..] = [1, 2, 3];
    let v: const u8[:] = b;
    grow(b, v);
    return digits(b);
}

fn reference() -> i64 {
    var b: u8[>..] = [1, 2, 3];
    let w = b;
    grow(b, w);
    return digits(b);
}

fn reference_field() -> i64 {
    var p = P { data: [1, 2, 3, 4, 5], other: [6, 7, 8, 9, 0] };
    let r = &p;
    fp(p, r.data);
    return digits(p.data);
}

fn holder() -> i64 {
    var arr: u8[5] = [1, 2, 3, 4, 5];
    var b = Buf { data: arr[..] };
    wr(b, arr);
    return digits(arr);
}

fn holder_copy() -> i64 {
    var buf: u8[5] = [1, 2, 3, 4, 5];
    let h = V { s: buf[..] };
    let w = h;
    put(buf, w.s);
    return digits(buf);
}

fn results() -> i64 {
    var buf: u8[5] = [1, 2, 3, 4, 5];
    let s, n = split(buf);
    put(buf, s);
    return digits(buf) + n;
}

fn callee_holder() -> u8 {
    var buf: u8[3]    = [1, 2, 3];
    var out: Tok[>..] = [];
    store_tok(out, buf);
    return first_after_write(out, buf);
}

fn whole_overlap() -> i64 {
    var buf: u8[5] = [1, 2, 3, 4, 5];
    put(buf[..], buf[3..]);
    return digits(buf);
}

fn main() {
    var x: u8[3] = [4, 5, 6];
    let y: u8[2] = [1, 1];
    print(
        "apart ", other_array(), " ", caller_params(), " ", whole_slice(), " ", whole_growable(), " ",
        whole_param(x, y), " ", const_holder(), " ", slice_result(),
    );
    print(
        "overlapping ", annotated(), " ", rebound(), " ", param_slice(), " ", field_view(), " ",
        growable_view(), " ", reference(), " ", reference_field(), " ", holder(), " ", holder_copy(), " ",
        results(), " ", callee_holder(), " ", whole_overlap(),
    );
}
