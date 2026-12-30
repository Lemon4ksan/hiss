// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: walks 53 155 53 53 53 6 18 9 12 15 6
// CHECK: views 50 50 50 502 50 503 502 351 50 50 6 53 8 307 51 50 50
// CHECK: references 4 50 4 50 8
// CHECK: holders 60 51 78
// CHECK: exits 50 50 50 1 1 1

// A `for` over an array iterates it in place (goose_spec.md §6.5): each
// element is read at its iteration, so the body's writes to later elements
// are seen. Lean's `for x in xs do` iterates the `Array` it starts with;
// where the body writes the array, hiss reads each element at its
// iteration.
//
// A slice is a view of its array and a reference names its referent: "a
// reference or slice retains its address or view, not a snapshot of its
// contents" (§2). Where the function writes the storage after a slice or
// reference local is bound and then reads the local, hiss reads it out of
// the storage at each use: a slice as a Hiss.View, `(s.of xs)`, a reference
// as its referent. Elsewhere the local is the copy it was. Translated to
// lean/HissTests/Gen/Views.lean.

struct P { a: i64[3], n: i64 }
struct Q { a: i64[4], n: i64 }
struct V { s: i64[:] }
struct R { v: i64[>..] }
struct Buf { data: i64[:], len: i64 = 0, }

fn set_last(s: i64[:]) { s[2] = 50; }

fn set_first(s: i64[:]) -> i64 {
    s[0] = 50;
    return 7;
}

fn grow(b: i64[>..]&) -> i64 {
    b.push(9);
    return 1;
}

fn total(s: const i64[:]) -> i64 {
    var t: i64 = 0;
    for x in s { t += x; }
    return t;
}

fn put(b: Buf&, x: i64) {
    b.data[b.len] = x;
    b.len += 1;
}

// The body writes an element the loop has yet to read.
fn walk_fixed() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var t:  i64    = 0;
    for x in xs {
        xs[2] = 50;
        t += x;
    }
    return t;
}

fn walk_indexed() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var t:  i64    = 0;
    for x, i in xs {
        xs[2] = 50;
        t += x * (i + 1);
    }
    return t;
}

fn walk_call() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var t:  i64    = 0;
    for x in xs {
        set_last(xs);
        t += x;
    }
    return t;
}

fn walk_growable() -> i64 {
    var b: i64[>..] = [1, 2, 3];
    var t: i64      = 0;
    for x in b {
        b[2] = 50;
        t += x;
    }
    return t;
}

fn walk_field() -> i64 {
    var p = P { a: [1, 2, 3], n: 0 };
    var t: i64 = 0;
    for x in p.a {
        p.a[2] = 50;
        t += x;
    }
    return t;
}

// Another field, which the loop does not walk.
fn walk_other_field() -> i64 {
    var p = P { a: [1, 2, 3], n: 0 };
    for x in p.a { p.n += x; }
    return p.n;
}

// The whole array assigned: its storage takes the new elements.
fn walk_assigned() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var t:  i64    = 0;
    for x in xs {
        xs = [7, 8, 9];
        t += x;
    }
    return t;
}

// An inner `for &y` over the same array writes every element.
fn walk_nested() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var t:  i64    = 0;
    for x in xs {
        for &y in xs { y += 1; }
        t += x;
    }
    return t;
}

// `for &x` writing only `x`, and reading the array's length.
fn ref_doubled() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    for &x in xs { x = x * 2; }
    return xs[0] + xs[1] + xs[2];
}

fn ref_len() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    for &x in xs { x = x + xs.len; }
    return xs[0] + xs[1] + xs[2];
}

fn walk_unwritten() -> i64 {
    let xs: i64[3] = [1, 2, 3];
    var t: i64 = 0;
    for x in xs { t += x; }
    return t;
}

// A slice local read after its array is written, which a copy would miss.
fn view_let() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..2];
    set_first(xs);
    return s[0];
}

fn view_direct() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..2];
    xs[0] = 50;
    return s[0];
}

fn view_whole() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s: i64[:] = xs;
    xs[1] = 50;
    return s[1];
}

// A slice of a slice, its bounds within the first.
fn view_sub() -> i64 {
    var xs: i64[4] = [1, 2, 3, 4];
    let s = xs[1..];
    let t = s[..^1];
    xs[2] = 50;
    return t[1] * 10 + t.len;
}

fn view_rebound() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var s = xs[0..2];
    s = xs[1..3];
    xs[1] = 50;
    return s[0];
}

fn view_cursor() -> i64 {
    var xs: i64[4] = [1, 2, 3, 4];
    var s:  i64[:] = xs;
    s = s[1..];
    xs[1] = 50;
    return s[0] * 10 + s.len;
}

// A growable array grown after the slice was taken: the slice keeps its
// length and sees the elements written (goose_spec.md §3.10, §5.1).
fn view_grown() -> i64 {
    var b: i64[>..] = [1, 2, 3];
    let s = b[0..2];
    b.push(4);
    b[0] = 50;
    return s[0] * 10 + s.len;
}

fn view_grown_call() -> i64 {
    var b: i64[>..] = [1, 2, 3];
    let s = b[..];
    let k = grow(b);
    b[1] = 50;
    return s.len * 100 + s[1] + k;
}

fn view_field() -> i64 {
    var q = Q { a: [1, 2, 3, 4], n: 0 };
    let s = q.a[1..3];
    q.a[1] = 50;
    return s[0];
}

fn view_param(r: i64[:]) -> i64 {
    let s = r[1..];
    r[1] = 50;
    return s[0];
}

// Read in each iteration, after the last one's write.
fn view_loop() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..2];
    var t: i64 = 0;
    for i in 3 {
        t += s[0];
        xs[0] = xs[0] + 1;
    }
    return t;
}

fn view_walked() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[..];
    var t: i64 = 0;
    for x in s {
        xs[2] = 50;
        t += x;
    }
    return t;
}

// An element read before a call that writes the array, a slice read after.
fn view_operand() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..2];
    return s[0] + set_first(xs);
}

fn view_reader() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..2];
    return total(s) * 100 + set_first(xs);
}

// Not read after the write: the copy it was.
fn view_unread() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..2];
    let a = s[0];
    xs[0] = 50;
    return a + xs[0];
}

// A limited array grown, not shrunk, while viewed.
fn view_limited() -> i64 {
    var l: i64[..8] = [1, 2, 3];
    let s = l[0..2];
    l.push(4);
    l[0] = 50;
    return s[0];
}

fn view_copied() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..2];
    let t = s;
    xs[0] = 50;
    return t[0];
}

// A write before a `break` or `continue` is seen after it, one before a
// `return` by a `defer`; one in a branch that returns is not seen after
// the `if`, and the slice stays a copy.
fn view_break() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..2];
    for i in 3 {
        if i == 1 {
            xs[0] = 50;
            break;
        }
    }
    return s[0];
}

fn view_continue() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..2];
    for i in 3 {
        if i == 0 {
            xs[0] = 50;
            continue;
        }
    }
    return s[0];
}

fn view_deferred(out: i64&, c: bool) {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..1];
    defer { out = s[0]; }
    if c {
        xs[0] = 50;
        return;
    }
}

fn view_returned(c: bool) -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let s = xs[0..2];
    if c {
        let a = s[0];
        xs[0] = 50;
        return a;
    }
    return s[0];
}

// References: a variable-size value bound without a written type, and `&x`.
fn ref_grown() -> i64 {
    var b: i64[>..] = [1, 2, 3];
    let w = b;
    b.push(4);
    return w.len;
}

fn ref_written() -> i64 {
    var b: i64[>..] = [1, 2, 3];
    let w = b;
    b[0] = 50;
    return w[0];
}

fn ref_field() -> i64 {
    var r = R { v: [1, 2, 3] };
    let w = r.v;
    r.v.push(4);
    return w.len;
}

fn ref_addr() -> i64 {
    var x: i64 = 1;
    let r = &x;
    x = 50;
    return r;
}

// `&x` read as a value is `x`.
fn ref_value() -> i64 {
    var x: i64 = 7;
    let r = &x;
    return r + 1;
}

// A slice held in a field, read through the holder only.
fn holder_self() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var v = V { s: xs[..] };
    v.s[1] = 60;
    return v.s[1];
}

fn holder_unwritten() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let v = V { s: xs[..] };
    let a = v.s[0];
    xs[0] = 50;
    return a + xs[0];
}

fn holder_buf() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var b = Buf { data: xs[..] };
    put(b, 7);
    put(b, 8);
    return b.data[0] * 10 + b.data[1];
}

fn main() {
    print(
        "walks ", walk_fixed(), " ", walk_indexed(), " ", walk_call(), " ", walk_growable(), " ", walk_field(), " ",
        walk_other_field(), " ", walk_assigned(), " ", walk_nested(), " ", ref_doubled(), " ", ref_len(), " ",
        walk_unwritten(),
    );
    var arr: i64[3] = [1, 2, 3];
    print(
        "views ", view_let(), " ", view_direct(), " ", view_whole(), " ", view_sub(), " ", view_rebound(), " ",
        view_cursor(), " ", view_grown(), " ", view_grown_call(), " ", view_field(), " ", view_param(arr), " ",
        view_loop(), " ", view_walked(), " ", view_operand(), " ", view_reader(), " ", view_unread(), " ",
        view_limited(), " ", view_copied(),
    );
    print("references ", ref_grown(), " ", ref_written(), " ", ref_field(), " ", ref_addr(), " ", ref_value());
    print("holders ", holder_self(), " ", holder_unwritten(), " ", holder_buf());
    var o1: i64 = 0;
    var o2: i64 = 0;
    view_deferred(o1, true);
    view_deferred(o2, false);
    print("exits ", view_break(), " ", view_continue(), " ", o1, " ", o2, " ", view_returned(true), " ", view_returned(false));
}
