// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: hiss 0.2.0 ok

import std;
import hiss from "..";

fn main() {
    let ver = hiss::version();
    assert(ver == "0.2.0");
    print("hiss ", ver, " ok");
}
