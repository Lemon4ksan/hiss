// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: hex_full_ok
// CHECK: hex_demo_skip_ok
// CHECK: hex_demo_io_ok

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

fn require_sub(out: const u8[:], needle: const u8[:], label: const u8[:]) {
    if !has_sub(out, needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out);
        exit(1);
    }
}

fn main() {
    let hex_src = """
namespace hex;

let INVALID: u8 = 16;

fn digit(n: u8) -> u8 {
    let over: u8 = 0 - ((9 - n) >> 7);
    return n + '0' + (over & 39);
}

fn value(c: u8) -> u8 {
    var v = INVALID;
    if c - '0' < 10 { v = c - '0'; }
    if (c | 0x20) - 'a' < 6 { v = (c | 0x20) - 'a' + 10; }
    return v;
}

simd fn encode_blocks<T>(out: u8[>..]&, src: const u8[:]) -> const u8[:] {
    var s = src;
    var text = default<T>();
    let n = text.len / 2;
    while s.len >= n {
        for i in n {
            text[2 * i] = digit(s[i] >> 4);
            text[2 * i + 1] = digit(s[i] & 15);
        }
        out.append(text);
        s = s[n..];
    }
    return s;
}

inline fn encode_bytes(out: u8[>..]&, src: const u8[:]) {
    let digits = "0123456789abcdef";
    for c in src { out.push(digits[c >> 4]); out.push(digits[c & 15]); }
}

fn encode(out: u8[>..]&, src: const u8[:]) {
    if src.len < 16 {
        encode_bytes(out, src);
    } else {
        var s = src;
        if s.len >= 64 { s = encode_blocks<u8[128]>(out, s); }
        if s.len >= 16 { s = encode_blocks<u8[32]>(out, s); }
        encode_bytes(out, s);
    }
}

simd fn decode_blocks<T>(out: u8[>..]&, src: const u8[:], seen: u8) -> const u8[:], u8 {
    var s = src;
    var bytes = default<T>();
    let n = bytes.len;
    var all = seen;
    while s.len >= 2 * n {
        var step: u8 = 0;
        for i in n {
            let a = value(s[2 * i]);
            let b = value(s[2 * i + 1]);
            step |= a | b;
            bytes[i] = a << 4 | (b & 15);
        }
        all |= step;
        out.append(bytes);
        s = s[2 * n..];
    }
    return s, all;
}

fn decode(out: u8[>..]&, src: const u8[:]) -> bool {
    if src.len % 2 != 0 { return false; }
    let start = out.len;
    var s = src;
    var seen: u8 = 0;
    if s.len >= 128 { s, seen = decode_blocks<u8[64]>(out, s, seen); }
    if s.len >= 32 { s, seen = decode_blocks<u8[16]>(out, s, seen); }
    if s.len >= 16 { s, seen = decode_blocks<u8[8]>(out, s, seen); }
    while s.len >= 2 {
        let a = value(s[0]);
        let b = value(s[1]);
        seen |= a | b;
        out.push(a << 4 | (b & 15));
        s = s[2..];
    }
    let valid = seen < INVALID;
    if !valid { out.resize(start); }
    return valid;
}
""";

    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let rel = hiss::default_emit_options();
    let clean = hiss::lean_of_source_opts("hex.goose", hex_src, rel, out, diags);
    if !clean {
        print("hex_full_ok skipped unexpectedly\n", diags[..], "\n", out[..]);
        exit(1);
    }
    require_sub(out[..], "def INVALID : UInt8 := 16", "hex_full_ok");
    require_sub(out[..], "def digit", "hex_full_ok");
    require_sub(out[..], "def value", "hex_full_ok");
    require_sub(out[..], "def encode_blocks__u8_128", "hex_full_ok");
    require_sub(out[..], "def encode_blocks__u8_32", "hex_full_ok");
    require_sub(out[..], "def encode_bytes", "hex_full_ok");
    require_sub(out[..], "def encode", "hex_full_ok");
    require_sub(out[..], "def decode_blocks__u8_64", "hex_full_ok");
    require_sub(out[..], "def decode_blocks__u8_16", "hex_full_ok");
    require_sub(out[..], "def decode_blocks__u8_8", "hex_full_ok");
    require_sub(out[..], "def decode", "hex_full_ok");
    require_sub(out[..], "(Array.replicate 128 (default : UInt8))", "hex_full_ok");
    require_sub(out[..], "(Array.replicate 64 (default : UInt8))", "hex_full_ok");
    require_sub(out[..], "Hiss.resizeShrink out", "hex_full_ok");
    if has_sub(out[..], "(default : T)") {
        print("hex_full_ok left uninstantiated (default : T)\n", out[..]);
        exit(1);
    }
    print("hex_full_ok");

    let demo_src = """
import std;
fn main() {
    var text: u8[>..] = [];
    print(text);
}
""";
    var dout:   u8[>..] = [];
    var ddiags: u8[>..] = [];
    let dclean = hiss::lean_of_source_opts("hex_demo.goose", demo_src, rel, dout, ddiags);
    if dclean || !has_sub(ddiags[..], "io builtin (use --io) print") {
        print("hex_demo_skip_ok mismatch\n", ddiags[..], "\n", dout[..]);
        exit(1);
    }
    if has_sub(dout[..], "def main : IO Unit := HexDemo.main") {
        print("hex_demo_skip_ok emitted top-level IO main without --io\n", dout[..]);
        exit(1);
    }
    print("hex_demo_skip_ok");

    var io_opts = hiss::default_emit_options();
    io_opts.allow_io = true;
    var io_out:   u8[>..] = [];
    var io_diags: u8[>..] = [];
    let io_clean = hiss::lean_of_source_opts("hex_demo.goose", demo_src, io_opts, io_out, io_diags);
    if !io_clean {
        print("hex_demo_io_ok skipped unexpectedly\n", io_diags[..], "\n", io_out[..]);
        exit(1);
    }
    require_sub(io_out[..], "def main : IO Unit := do", "hex_demo_io_ok");
    require_sub(io_out[..], "end HexDemo\n\ndef main : IO Unit := HexDemo.main\n", "hex_demo_io_ok");
    let pure_main_src = """
fn main() {
    let _ = 1;
}
""";
    var pm_out:   u8[>..] = [];
    var pm_diags: u8[>..] = [];
    let pm_clean = hiss::lean_of_source_opts("pure_demo.goose", pure_main_src, io_opts, pm_out, pm_diags);
    if !pm_clean || has_sub(pm_out[..], "def main : IO Unit :=") {
        print("hex_demo_io_ok emitted IO main for pure Unit main\n", pm_diags[..], "\n", pm_out[..]);
        exit(1);
    }
    print("hex_demo_io_ok");
}
