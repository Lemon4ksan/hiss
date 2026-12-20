// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Standalone CLI entry point for hiss.

import std;
import os;
import hiss from "..";

struct CliArgs {
    cmd:            u8[..16]  = [],
    in_path:        u8[..256] = [],
    out_path:       u8[..256] = [],
    ns:             u8[..128] = [],
    fn_filter:      u8[..256] = [],
    root_dir:       u8[..256] = [],
    debug_mode:     bool      = false,
    follow_imports: bool      = false,
    strict:         bool      = false,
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
    print("  hiss lean <file.goose> [-o out.lean] [--namespace N] [--fn glob,...]\n");
    print("            [--mode release|debug] [--follow-imports] [--root dir] [--strict]\n");
    print("  hiss check <file.goose> [--fn glob,...] [--mode release|debug]\n");
    print("             [--follow-imports] [--root dir]\n");
    print("  hiss --version | hiss version\n");
}

fn read_arg(i: i64, buf: u8[>..]&) -> const u8[:] {
    buf.clear();
    arg(i, buf);
    return buf[..];
}

fn parse_flag_with_val(a: const u8[:], i: i64, argc: i64, buf: u8[>..]&, out: CliArgs&) -> bool, bool {
    if a != "-o" && a != "--namespace" && a != "--fn" && a != "--mode" && a != "--root" {
        return false, true;
    }
    if i + 1 >= argc { return true, false; }
    let v = read_arg(i + 1, buf);
    if a == "-o" { set_str(out.out_path, v); return true, true; }
    if a == "--namespace" { set_str(out.ns, v); return true, true; }
    if a == "--fn" { set_str(out.fn_filter, v); return true, true; }
    if a == "--root" { set_str(out.root_dir, v); return true, true; }
    if v == "debug" { out.debug_mode = true; return true, true; }
    if v == "release" { out.debug_mode = false; return true, true; }
    return true, false;
}

fn parse_cli(out: CliArgs&) -> bool, bool {
    let argc = arg_count();
    if argc <= 1 { return false, false; }
    var buf: u8[>..] = [];
    var i:   i64     = 1;
    let first = read_arg(i, buf);
    if first == "--version" || first == "version" { return true, true; }
    if first == "--help" || first == "-h" || first == "help" { return false, true; }
    if first != "lean" && first != "check" { return false, false; }
    set_str(out.cmd, first);
    i = i + 1;
    for step in argc {
        if i >= argc { break; }
        var cur: u8[>..] = [];
        let a = read_arg(i, cur);
        let took, ok = parse_flag_with_val(a, i, argc, buf, out);
        if !ok { return false, false; }
        if took { i = i + 2; continue; }
        if a == "--strict" { out.strict = true; i = i + 1; continue; }
        if a == "--follow-imports" { out.follow_imports = true; i = i + 1; continue; }
        if a.len > 0 && a[0] == '-' { return false, false; }
        if out.in_path.len == 0 { set_str(out.in_path, a); i = i + 1; continue; }
        return false, false;
    }
    return out.in_path.len > 0, false;
}

fn make_opts(args: const CliArgs&) -> hiss::EmitOptions {
    var opts = hiss::default_emit_options();
    set_str(opts.ns, args.ns[..]);
    set_str(opts.fn_filter, args.fn_filter[..]);
    set_str(opts.root_dir, args.root_dir[..]);
    opts.debug_mode = args.debug_mode;
    opts.follow_imports = args.follow_imports;
    return opts;
}

fn run_lean(args: const CliArgs&) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let opts = make_opts(args);
    let io_ok, all_ok = hiss::lean_of_file_opts(args.in_path[..], opts, out, diags);
    if diags.len > 0 {
        write_stderr(diags[..]);
    }
    if !io_ok { exit(2); }
    if args.out_path.len > 0 {
        if !write_file(args.out_path[..], out[..]) {
            write_stderr(args.out_path[..]);
            write_stderr(": error: failed to write output file\n");
            exit(2);
        }
    } else {
        print(out[..]);
    }
    if args.strict && !all_ok { exit(1); }
}

fn run_check(args: const CliArgs&) {
    var report: u8[>..] = [];
    let opts = make_opts(args);
    let io_ok, _ = hiss::check_file_opts(args.in_path[..], opts, report);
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
        if ok { print("hiss ", hiss::version(), "\n"); }
        else { print_usage(); }
        return;
    }
    if !ok {
        print_usage();
        exit(2);
    }
    if opts.cmd[..] == "lean" { run_lean(opts); }
    else { run_check(opts); }
}
