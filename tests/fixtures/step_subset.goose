// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: sub_bytes 20 30
// CHECK: take_prefix 10 20 2 true
// CHECK: sum_i32 25
// CHECK: first_gt 1 7
// CHECK: sub_i32 7 3
// CHECK: find_item 42
// CHECK: counter 7 3 true
// CHECK: run_steps 14 4 true
// CHECK: div_step 5 0

// PR 1 functional step subset fixture translated to lean/HissTests/Gen/StepSubset.lean.
import std;

struct Counter {
    total: i32  = 0,
    steps: u16  = 0,
    ok:    bool = true,
}

struct Item {
    key: u16 = 0,
    val: i32 = 0,
}

fn sub_bytes(data: const u8[:], lo: i64, hi: i64) -> const u8[:] {
    return data[lo..hi];
}

fn take_prefix(data: const u8[:], n: i64, pos: i64&) -> const u8[:], bool {
    guard pos >= 0 && n >= 0 && n <= data.len - pos else {
        return data[..0], false;
    }
    let start = pos;
    pos += n;
    return data[start..pos], true;
}

fn sum_i32(xs: const i32[:]) -> i64 {
    var acc: i64 = 0;
    for x in xs {
        acc += x;
    }
    return acc + xs.len;
}

fn first_gt(xs: const i32[:], thresh: i32) -> i64, i32 {
    for x, i in xs {
        if x > thresh {
            return i, x;
        }
    }
    return -1, 0;
}

fn sub_i32(xs: const i32[:], lo: i64, hi: i64) -> const i32[:] {
    return xs[lo..hi];
}

fn find_item_val(items: const Item[:], target: u16) -> i32 {
    for it, i in items {
        if it.key == target && i >= 0 {
            return it.val;
        }
    }
    return -1;
}

fn inc_scalar(v: i64&) -> i32 {
    v += 1;
    return v as! i32;
}

fn make_counter(base: i32, extra: u8) -> Counter {
    var c = Counter { .. };
    c.total = base;
    c.steps = extra;
    c.total += 2;
    c.steps++;
    return c;
}

fn step_counter(c: Counter&, delta: i32, div_by: i32) -> i32, bool {
    c.total += delta;
    c.steps++;
    c.ok = div_by != 0 && (c.total / div_by) > 0;
    return c.total, c.ok;
}

fn div_counter(c: Counter&, denom: i32) -> i32 {
    c.total /= denom;
    c.steps = if denom > 1 { c.steps } else { 0 };
    return c.total;
}

fn run_steps(seed: i32, use_second: bool) -> Counter {
    var c = make_counter(seed, 1);
    var p: i64 = 1;
    let bumped = inc_scalar(p);
    c.total = if use_second { bumped } else { c.total };
    let _ = if use_second { c.step_counter(5, 2) } else { c.step_counter(1, 0) };
    step_counter(c, 4, 3);
    c.total = c.total + inc_scalar(p);
    return c;
}

fn main() {
    let bytes: u8[4] = [10, 20, 30, 40];
    let sb = sub_bytes(bytes[..], 1, 3);
    print("sub_bytes ", sb[0], " ", sb[1]);

    var pos: i64 = 0;
    let pref, pok = take_prefix(bytes[..], 2, pos);
    print("take_prefix ", pref[0], " ", pref[1], " ", pos, " ", pok);

    let nums: i32[4] = [2, 7, 3, 9];
    print("sum_i32 ", sum_i32(nums[..]));

    let fi, fv = first_gt(nums[..], 5);
    print("first_gt ", fi, " ", fv);

    let sn = sub_i32(nums[..], 1, 3);
    print("sub_i32 ", sn[0], " ", sn[1]);

    let items: Item[2] = [Item { key: 1, val: 11 }, Item { key: 9, val: 42 }];
    print("find_item ", find_item_val(items[..], 9));

    let mc = make_counter(5, 2);
    print("counter ", mc.total, " ", mc.steps, " ", mc.ok);

    let rc = run_steps(3, true);
    print("run_steps ", rc.total, " ", rc.steps, " ", rc.ok);

    var dc = Counter { total: 10, steps: 2, ok: true };
    let dv = div_counter(dc, 2);
    dc.steps = 0;
    print("div_step ", dv, " ", dc.steps);
}
