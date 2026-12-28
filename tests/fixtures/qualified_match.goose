// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: code 2 1 0
// CHECK: classify 1 1 2 3 4 5 0

// Match patterns that name constants of a namespace: qualified, listed,
// negated and as range bounds; translated to lean/HissTests/Gen/QualifiedMatch.lean.
namespace codes;

let ERR_A: i64 = -1;
let ERR_B: i64 = -2;
let LIMIT: i64 = 5;
let LO:    i64 = 10;
let HI = 20;

fn code(e: i64) -> i64 {
    match e {
        codes::ERR_A => 1,
        codes::ERR_B => 2,
        _ => 0,
    }
}

fn classify(e: i64) -> i64 {
    return match e {
        codes::ERR_A, codes::ERR_B => 1,
        -codes::LIMIT => 2,
        -codes::HI..-codes::LIMIT => 3,
        codes::LO..codes::HI => 4,
        codes::HI => 5,
        _ => 0,
    };
}

fn ::main() {
    print("code ", codes::code(-2), " ", codes::code(-1), " ", codes::code(3));
    print("classify ", codes::classify(-1), " ", codes::classify(-2), " ", codes::classify(-5), " ", codes::classify(-12), " ", codes::classify(15), " ", codes::classify(20), " ", codes::classify(3));
}
