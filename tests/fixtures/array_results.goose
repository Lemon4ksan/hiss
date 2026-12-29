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
// CHECK: split ab cd true [cd:ab] []
// CHECK: swapped [yzx] []
// CHECK: digit_count 3 122 304
// CHECK: after_eq xy true 2 -1
// CHECK: words one|two three 3

// Functions returning a growable byte array (`u8[>..]`, `u8[>..<]`), alone
// or among several results: a value the caller owns, built with what
// builders use (`push`, `append`, `resize`, `pop`), a literal or a slice;
// and callers binding, growing, appending, passing on, comparing, indexing
// and iterating the array a call returns, receiving several results,
// assigning them and forwarding them. Translated to
// lean/HissTests/Gen/ArrayResults.lean.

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

// Several results, two arrays among them: the bytes before the first
// `sep`, those after it, and whether there is one.
fn split_at(s: const u8[:], sep: u8) -> u8[>..], u8[>..], bool {
    var head: u8[>..] = [];
    var tail: u8[>..] = [];
    var found = false;
    for c in s {
        if found {
            tail.push(c);
        } else if c == sep {
            found = true;
        } else {
            head.push(c);
        }
    }
    return head, tail, found;
}

// The array second.
fn digit_count(s: const u8[:]) -> i64, u8[>..] {
    var digits: u8[>..] = [];
    for c in s {
        if c >= '0' && c <= '9' { digits.push(c); }
    }
    return digits.len, digits;
}

// The rest after a key, false if the key is not there.
fn after_key(s: const u8[:], key: const u8[:]) -> u8[>..], bool {
    if s.len < key.len || s[..key.len] != key { return [], false; }
    return s[key.len..], true;
}

// Forwarded whole.
fn after_eq(s: const u8[:]) -> u8[>..], bool {
    return after_key(s, "=");
}

// A builder too: the results first, then the builder.
fn take_word(dst: u8[>..]&, s: const u8[:]) -> u8[>..], i64 {
    var i: i64 = 0;
    while i < s.len && s[i] != ' ' {
        dst.push(s[i]);
        i += 1;
    }
    var rest: u8[>..] = [];
    if i < s.len { rest.append(s[i + 1..]); }
    return rest, i;
}

fn key_value(s: const u8[:]) -> u8[>..] {
    let k, v, ok = split_at(s, '=');
    var out: u8[>..] = [];
    if !ok { return out; }
    out.append(v);
    out.push(':');
    out.append(k);
    return out;
}

fn swapped(s: const u8[:]) -> u8[>..] {
    var k: u8[>..] = [];
    var v: u8[>..] = [];
    var ok = false;
    k, v, ok = split_at(s, ',');
    if ok { v.append(k); }
    return v;
}

fn digits_marked(s: const u8[:]) -> i64 {
    var n, d = digit_count(s);
    d.push('#');
    return n * 100 + d.len;
}

fn after_eq_len(s: const u8[:]) -> i64 {
    let rest, ok = after_eq(s);
    if !ok { return -1; }
    return rest.len;
}

fn words(s: const u8[:]) -> u8[>..] {
    var out: u8[>..] = [];
    let rest, n = take_word(out, s);
    if n > 0 { out.push('|'); }
    out.append(rest);
    return out;
}

// A call standing alone drops its results.
fn dropped(s: const u8[:]) -> i64 {
    split_at(s, '=');
    return s.len;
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
    let k, v, ok = split_at("ab=cd", '=');
    print("split ", k, " ", v, " ", ok, " [", key_value("ab=cd"), "] [", key_value("abcd"), "]");
    print("swapped [", swapped("x,yz"), "] [", swapped("xyz"), "]");
    let n, digits = digit_count("a1b22");
    print("digit_count ", n, " ", digits, " ", digits_marked("a1b22"));
    let tail, found = after_eq("=xy");
    print("after_eq ", tail, " ", found, " ", after_eq_len("=xy"), " ", after_eq_len("xy"));
    print("words ", words("one two three"), " ", dropped("a=b"));
}
