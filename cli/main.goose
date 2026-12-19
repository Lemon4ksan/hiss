// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Standalone CLI entry point for hiss.

import std;
import os;
import hiss from "..";

struct CliArgs {
    cmd:      u8[..16]  = [],
    in_path:  u8[..256] = [],
    out_path: u8[..256] = [],
    ns:       u8[..128] = [],
    strict:   bool      = false,
}

fn set_str<B>(dst: B&, src: const u8[:]) {
    dst.clear();
    for b in src {
        if dst.len < dst.cap {
            dst.push(b);
        }
    }
}

fn print_usage() {
    print("Usage:\n");
    print("  hiss lean <file.goose> [-o out.lean] [--namespace N] [--strict]\n");
    print("  hiss check <file.goose>\n");
    print("  hiss --version | hiss version\n");
}

fn read_arg(i: i64, buf: u8[>..]&) -> const u8[:] {
    buf.clear();
    arg(i, buf);
    return buf[..];
}

fn parse_cli(out: CliArgs&) -> bool, bool {
    let argc = arg_count();
    if argc <= 1 {
        return false, false;
    }
    var buf: u8[>..] = [];
    var i:   i64     = 1;
    let first = read_arg(i, buf);
    if first == "--version" || first == "version" {
        return true, true;
    }
    if first == "--help" || first == "-h" || first == "help" {
        return false, true;
    }
    if first != "lean" && first != "check" {
        return false, false;
    }
    set_str(out.cmd, first);
    i = i + 1;
    for step in argc {
        if i >= argc { break; }
        var cur: u8[>..] = [];
        let a = read_arg(i, cur);
        if a == "-o" {
            if i + 1 >= argc { return false, false; }
            set_str(out.out_path, read_arg(i + 1, buf));
            i = i + 2;
        } else if a == "--namespace" {
            if i + 1 >= argc { return false, false; }
            set_str(out.ns, read_arg(i + 1, buf));
            i = i + 2;
        } else if a == "--strict" {
            out.strict = true;
            i = i + 1;
        } else if a.len > 0 && a[0] == '-' {
            return false, false;
        } else if out.in_path.len == 0 {
            set_str(out.in_path, a);
            i = i + 1;
        } else {
            return false, false;
        }
    }
    return out.in_path.len > 0, false;
}

fn run_lean(opts: const CliArgs&) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let io_ok, all_ok = hiss::lean_of_file(opts.in_path[..], opts.ns[..], out, diags);
    if diags.len > 0 {
        write_stderr(diags[..]);
    }
    if !io_ok {
        exit(2);
    }
    if opts.out_path.len > 0 {
        if !write_file(opts.out_path[..], out[..]) {
            write_stderr(opts.out_path[..]);
            write_stderr(": error: failed to write output file\n");
            exit(2);
        }
    } else {
        print(out[..]);
    }
    if opts.strict && !all_ok {
        exit(1);
    }
}

fn run_check(opts: const CliArgs&) {
    var report: u8[>..] = [];
    let io_ok, _ = hiss::check_file(opts.in_path[..], report);
    if !io_ok {
        write_stderr(report[..]);
        exit(2);
    }
    print(report[..]);
}

fn main() {
    var opts = CliArgs { .. };
    let ok, is_meta = parse_cli(opts);
    if is_meta {
        if ok {
            print("hiss ", hiss::version(), "\n");
        } else {
            print_usage();
        }
        return;
    }
    if !ok {
        print_usage();
        exit(2);
    }
    if opts.cmd[..] == "lean" {
        run_lean(opts);
    } else {
        run_check(opts);
    }
}
