// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Configuration options and bounded string helpers for hiss.

import std;
import model.db;

struct Config {
    roots:              u8[..128][..16]  = [],
    include:            u8[..128][..256] = [],
    exclude:            u8[..128][..256] = [],
    functions:          u8[..128][..256] = [],
    pkg_map:            u8[..4096]       = [],
    cache_dir:          u8[..512]        = [],
    strict:             bool             = false,
    debug_mode:         bool             = false,
    follow_imports:     bool             = false,
    bounded_loops:      bool             = false,
    roots_overflow:     bool             = false,
    include_overflow:   bool             = false,
    exclude_overflow:   bool             = false,
    functions_overflow: bool             = false,
    str_truncated:      bool             = false,
    overflow_count:     i32              = 0,
}

fn append_pkg_map_entry(dst: u8[..4096]&, entry: const u8[:]) -> bool {
    let t = trim_ascii_ws(entry);
    let eq = slice_find(t, "=");
    guard eq > 0 && inc_i64(eq) < t.len else { return false; }
    for b in t {
        guard b != '\n' && b != '\r' else { return false; }
    }
    let sep: i64 = if dst.len > 0 { 1 } else { 0 };
    guard add_i64(add_i64(dst.len, sep), t.len) <= dst.cap else { return false; }
    if sep > 0 { dst.push('\n'); }
    for b in t { dst.push(b); }
    return true;
}

fn copy_bounded_str_checked<B>(dst: B&, src: const u8[:]) -> bool {
    dst.clear();
    let ok = src.len <= dst.cap;
    for b in src {
        if dst.len < dst.cap {
            dst.push(b);
        }
    }
    return ok;
}

fn copy_bounded_str<B>(dst: B&, src: const u8[:]) {
    copy_bounded_str_checked(dst, src);
}

fn push_bounded_str_checked<A>(arr: A&, val: const u8[:]) -> bool {
    guard arr.len < arr.cap else { return false; }
    var item: u8[..128] = [];
    let fits = copy_bounded_str_checked(item, val);
    arr.push(item);
    return fits;
}

fn push_bounded_str<A>(arr: A&, val: const u8[:]) {
    push_bounded_str_checked(arr, val);
}

fn note_config_overflow(cfg: Config&, is_cap: bool, is_root: bool, is_inc: bool, is_exc: bool, is_fn: bool) {
    cfg.overflow_count = inc_i32(cfg.overflow_count);
    if !is_cap { cfg.str_truncated = true; }
    if is_root { cfg.roots_overflow = true; }
    if is_inc { cfg.include_overflow = true; }
    if is_exc { cfg.exclude_overflow = true; }
    if is_fn { cfg.functions_overflow = true; }
}

fn add_root(cfg: Config&, val: const u8[:]) -> bool {
    let ok = push_bounded_str_checked(cfg.roots, val);
    if !ok { note_config_overflow(cfg, cfg.roots.len < cfg.roots.cap, true, false, false, false); }
    return ok;
}

fn add_include(cfg: Config&, val: const u8[:]) -> bool {
    let ok = push_bounded_str_checked(cfg.include, val);
    if !ok { note_config_overflow(cfg, cfg.include.len < cfg.include.cap, false, true, false, false); }
    return ok;
}

fn add_exclude(cfg: Config&, val: const u8[:]) -> bool {
    let ok = push_bounded_str_checked(cfg.exclude, val);
    if !ok { note_config_overflow(cfg, cfg.exclude.len < cfg.exclude.cap, false, false, true, false); }
    return ok;
}

fn add_function(cfg: Config&, val: const u8[:]) -> bool {
    let ok = push_bounded_str_checked(cfg.functions, val);
    if !ok { note_config_overflow(cfg, cfg.functions.len < cfg.functions.cap, false, false, false, true); }
    return ok;
}

fn config_has_overflow(cfg: const Config&) -> bool {
    return cfg.overflow_count > 0 || cfg.str_truncated || cfg.roots_overflow
        || cfg.include_overflow || cfg.exclude_overflow || cfg.functions_overflow;
}

fn default_config() -> Config {
    var cfg = Config { .. };
    push_bounded_str(cfg.functions, "*");
    return cfg;
}
