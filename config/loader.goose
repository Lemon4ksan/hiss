// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Configuration options and bounded string helpers for hiss.

import std;
import model.db;

struct Config {
    roots:          u8[..128][..16] = [],
    include:        u8[..128][..32] = [],
    exclude:        u8[..128][..32] = [],
    functions:      u8[..128][..32] = [],
    strict:         bool            = false,
    debug_mode:     bool            = false,
    follow_imports: bool            = false,
}

fn copy_bounded_str<B>(dst: B&, src: const u8[:]) {
    dst.clear();
    for b in src {
        if dst.len < dst.cap {
            dst.push(b);
        }
    }
}

fn push_bounded_str<A>(arr: A&, val: const u8[:]) {
    guard arr.len < arr.cap else { return; }
    var item: u8[..128] = [];
    copy_bounded_str(item, val);
    arr.push(item);
}

fn default_config() -> Config {
    var cfg = Config { .. };
    push_bounded_str(cfg.functions, "*");
    return cfg;
}
