// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: kw_include_param_ok
// CHECK: kw_local_ok
// CHECK: kw_field_const_fn_ok

import std;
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

fn main() {
    // `include` and the other keywords of Lean's token table are quoted.
    check_emit(
        "fn flag(out: u8[>..]&, include: bool) { if include { out.push(1); } else { out.push(0); } }",
        "def flag (out : Array UInt8) («include» : Bool) : Array UInt8 := Id.run do\n  let mut out := out\n  if «include» then",
        "kw_include_param_ok",
    );
    check_emit(
        "fn f(omit: i64, seal: i64) -> i64 { let bif = omit + seal; var recall = bif; recall += 1; return recall; }",
        "  let «bif» := «omit» + «seal»\n  let mut «recall» := «bif»\n  «recall» := «recall» + (1)",
        "kw_local_ok",
    );
    check_emit(
        "struct Opts { include: bool, nofun: i64 } let unseal: i64 = 3; fn omit(o: Opts) -> i64 { if o.include { return o.nofun + unseal; } return 0; }",
        "def «omit» (o : Opts) : Int64 := Id.run do\n  if o.«include» then\n    return o.«nofun» + «unseal»",
        "kw_field_const_fn_ok",
    );
}
