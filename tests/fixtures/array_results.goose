// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: letters abc []
// CHECK: greeting hello [] 0
// CHECK: middle ell
// CHECK: trimmed [ab] []
// CHECK: stack ad
// CHECK: doubled xxyy
// CHECK: digits 12 ab
// CHECK: joined ab,cd
// CHECK: word 4 xyz! 3
// CHECK: refilled pqr
// CHECK: hello true false
// CHECK: first 109
// CHECK: sum 294
// CHECK: with_digits 42ab

// Functions returning a growable byte array (`u8[>..]`, `u8[>..<]`): a
// value the caller owns, built with what builders use (`push`, `append`,
// `resize`, `pop`), a literal or a slice; and callers binding, growing,
// appending, passing on, comparing, indexing and iterating the array a
// call returns. Translated to lean/HissTests/Gen/ArrayResults.lean.

fn letters(first: u8, n: i64) -> u8[>..] {
    var out: u8[>..] = [];
    for i in n {
        out.push(first + (i as! u8));
    }
    return out;
}

fn greeting() -> u8[>..] {
    return "hello";
}

fn nothing() -> u8[>..] {
    return [];
}

fn middle(s: const u8[:], lo: i64, hi: i64) -> u8[>..] {
    return s[lo..hi];
}

fn trimmed(s: const u8[:]) -> u8[>..] {
    var out: u8[>..] = [];
    out.append(s);
    while out.len > 0 && out[out.len - 1] == ' ' {
        out.resize(out.len - 1);
    }
    return out;
}

// A grow-shrink array: `-` takes back the last byte.
fn stack(s: const u8[:]) -> u8[>..<] {
    var out: u8[>..<] = [];
    for c in s {
        if c == '-' {
            if out.len > 0 { out.pop(); }
        } else {
            out.push(c);
        }
    }
    return out;
}

fn doubled(s: const u8[:]) -> u8[>..] {
    var out: u8[>..] = [];
    for c in s {
        out.push(c);
        out.push(c);
    }
    out
}

// The digits go to the builder, the rest is the result.
fn take_digits(dst: u8[>..]&, s: const u8[:]) -> u8[>..] {
    var rest: u8[>..] = [];
    for c in s {
        if c >= '0' && c <= '9' { dst.push(c); } else { rest.push(c); }
    }
    return rest;
}

fn joined(a: const u8[:], b: const u8[:]) -> u8[>..] {
    var out: u8[>..] = [];
    out.append(trimmed(a));
    out.push(',');
    out.append(trimmed(b));
    return out;
}

fn letters_len(n: i64) -> i64 {
    let w = letters('a', n);
    return w.len;
}

fn shouted(n: i64) -> u8[>..] {
    var w = letters('x', n);
    w.push('!');
    return w;
}

fn count_of(s: const u8[:], c: u8) -> i64 {
    var k: i64 = 0;
    for b in s {
        if b == c { k += 1; }
    }
    return k;
}

fn ls_in_greeting() -> i64 {
    return count_of(greeting(), 'l');
}

fn refilled(n: i64) -> u8[>..] {
    var w: u8[>..] = [];
    w.append("old");
    w = letters('p', n);
    return w;
}

fn is_greeting(s: const u8[:]) -> bool {
    return greeting() == s;
}

fn first_of(n: i64) -> u8 {
    return letters('m', n)[0];
}

fn sum_of(n: i64) -> i64 {
    var t: i64 = 0;
    for c in letters('a', n) {
        t += c;
    }
    return t;
}

fn with_digits(s: const u8[:]) -> u8[>..] {
    var d: u8[>..] = [];
    let rest = take_digits(d, s);
    d.append(rest);
    return d;
}

fn main() {
    print("letters ", letters('a', 3), " [", letters('a', 0), "]");
    print("greeting ", greeting(), " [", nothing(), "] ", nothing().len);
    print("middle ", middle("hello", 1, 4));
    print("trimmed [", trimmed("ab  "), "] [", trimmed("   "), "]");
    print("stack ", stack("ab-c-d"));
    print("doubled ", doubled("xy"));
    var d: u8[>..] = [];
    let rest = take_digits(d, "a1b2");
    print("digits ", d, " ", rest);
    print("joined ", joined("ab ", "cd  "));
    print("word ", letters_len(4), " ", shouted(3), " ", ls_in_greeting() + 1);
    print("refilled ", refilled(3));
    print("hello ", is_greeting("hello"), " ", is_greeting("help"));
    print("first ", first_of(2));
    print("sum ", sum_of(3));
    print("with_digits ", with_digits("a4b2"));
}
