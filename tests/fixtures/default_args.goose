// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: five 5000000000
// CHECK: clip 45 shift 1073741825 label 7 zt 4003
// CHECK: widen 8 level 15 ufcs 3 stmt 11 lowered true false

// Calls that leave out defaulted parameters (goose_spec.md §7.1); translated
// to lean/HissTests/Gen/DefaultArgs.lean.

let LIMIT: i64 = 40;

let SMALL: u8 = 7;

enum Level { Low, High }

fn stamp(secs: i64, nsec: i64 = 0) -> i64 { return secs * 1000000000 + nsec; }

fn clip(n: i64, limit: i64 = LIMIT) -> i64 {
    if n > limit { return limit; }
    return n;
}

fn shifted(n: i64, by: i64 = 1 << 30) -> i64 { return n + by; }

fn label_len(s: const u8[:], suffix: const u8[:] = "") -> i64 { return s.len + suffix.len; }

fn zt(secs: i64, nsec: i64 = 0, offset: i64 = -1) -> i64 { return secs * 1000 + nsec + offset; }

fn widen_small(n: i64, s: i64 = SMALL) -> i64 { return n + s; }

fn level_code(n: i64, l: Level = Level.High) -> i64 {
    if l == Level.High { return n * 2; }
    return n;
}

fn add_to(out: u8[>..]&, b: u8 = 9) { out.push(b); }

fn plus(a: i64, b: i64 = 2) -> i64 { return a + b; }

fn halve(a: i64, b: i64 = 2) -> i64 { return a / b; }

fn five() -> i64 { return stamp(5); }

fn use_clip(n: i64) -> i64 { return clip(n) + clip(n, 5); }

fn use_shift() -> i64 { return shifted(1); }

fn use_label() -> i64 { return label_len("abc") + label_len("ab", "cd"); }

fn use_zt() -> i64 { return zt(2) + zt(2, 5); }

fn use_widen() -> i64 { return widen_small(1); }

fn use_level() -> i64 { return level_code(5) + level_code(5, Level.Low); }

fn use_ufcs(n: i64) -> i64 { return n.plus(); }

fn use_stmt() -> i64 {
    var o: u8[>..] = [];
    add_to(o);
    add_to(o, 1);
    return o.len + o[0];
}

fn lowered(n: i64) -> bool { return n > 0 && halve(n) == 5; }

fn main() {
    print("five ", five());
    print("clip ", use_clip(100), " shift ", use_shift(), " label ", use_label(), " zt ", use_zt());
    print("widen ", use_widen(), " level ", use_level(), " ufcs ", use_ufcs(1), " stmt ", use_stmt(), " lowered ", lowered(10), " ", lowered(-1));
}
