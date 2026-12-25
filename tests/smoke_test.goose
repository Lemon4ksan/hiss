// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: hiss version ok

import std;
import hiss from "..";

fn main() {
    let ver = hiss::version();
    var buf: u8[>..] = [];
    assert(read_file("version.txt", buf));
    var end = buf.len;
    while end > 0 && (buf[end - 1] == '\n' || buf[end - 1] == '\r' || buf[end - 1] == ' ') {
        end--;
    }
    assert(ver == buf[..end]);
    print("hiss version ok");
}
