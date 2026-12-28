// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Standalone CLI entry point for hiss.

import std;
import os;
import hiss from "..";

struct CliArgs {
    cmd:            u8[..16]   = [],
    in_path:        u8[..512]  = [],
    out_path:       u8[..512]  = [],
    ns:             u8[..128]  = [],
    fn_filter:      u8[..4096] = [],
    root_dir:       u8[..512]  = [],
    pkg_map:        u8[..4096] = [],
    debug_mode:     bool       = false,
    follow_imports: bool       = false,
    bounded_loops:  bool       = false,
    strict:         bool       = false,
    allow_io:       bool       = false,
}

fn append_cli_pkg_map(dst: u8[..4096]&, entry: const u8[:]) -> bool {
    guard entry.len > 2 else { return false; }
    var eq: i64 = -1;
    for i in entry.len {
        let b = entry[i];
        guard b != '\n' && b != '\r' else { return false; }
        if b == '=' && eq < 0 { eq = i; }
    }
    guard eq > 0 && eq + 1 < entry.len else {
        write_stderr("hiss: error: --pkg-map expects name=path\n");
        return false;
    }
    let sep: i64 = if dst.len > 0 { 1 } else { 0 };
    guard dst.len + sep + entry.len <= dst.cap else {
        write_stderr("hiss: error: --pkg-map exceeds buffer limit\n");
        return false;
    }
    if sep > 0 { dst.push('\n'); }
    for b in entry { dst.push(b); }
    return true;
}

fn set_str<B>(dst: B&, src: const u8[:]) -> bool {
    guard src.len <= dst.cap else {
        write_stderr("hiss: error: argument exceeds buffer limit\n");
        return false;
    }
    dst.clear();
    for b in src {
        dst.push(b);
    }
    return true;
}

fn print_usage() {
    print("Usage:\n");
    print("  hiss lean <file.goose> [-o out.lean] [--namespace N] [--fn glob,...]\n");
    print("            [--mode release|debug] [--follow-imports] [--root dir] [--pkg-map name=path]\n");
    print("            [--bounded-loops] [--io] [--strict]\n");
    print("  hiss check <file.goose> [--fn glob,...] [--mode release|debug]\n");
    print("             [--follow-imports] [--root dir] [--pkg-map name=path] [--io] [--strict]\n");
    print("  hiss --version | hiss version\n");
}

fn read_arg(i: i64, buf: u8[>..]&) -> const u8[:] {
    buf.clear();
    arg(i, buf);
    return buf[..];
}

fn parse_flag_with_val(a: const u8[:], i: i64, argc: i64, buf: u8[>..]&, out: CliArgs&) -> bool, bool {
    if a != "-o" && a != "--namespace" && a != "--fn" && a != "--mode" && a != "--root" && a != "--pkg-map" {
        return false, true;
    }
    if i + 1 >= argc { return true, false; }
    let v = read_arg(i + 1, buf);
    if a == "-o" { return true, set_str(out.out_path, v); }
    if a == "--namespace" { return true, set_str(out.ns, v); }
    if a == "--fn" { return true, set_str(out.fn_filter, v); }
    if a == "--root" { return true, set_str(out.root_dir, v); }
    if a == "--pkg-map" { return true, append_cli_pkg_map(out.pkg_map, v); }
    if v == "debug" { out.debug_mode = true; return true, true; }
    if v == "release" { out.debug_mode = false; return true, true; }
    return true, false;
}

fn parse_cli(out: CliArgs&) -> bool, bool {
    let argc = arg_count();
    if argc <= 1 { return false, false; }
    var buf: u8[>..] = [];
    var cur: u8[>..] = [];
    var i:   i64     = 1;
    let first = read_arg(i, buf);
    if first == "--version" || first == "version" {
        if argc == 2 { return true, true; }
        return false, false;
    }
    if first == "--help" || first == "-h" || first == "help" {
        if argc == 2 { return false, true; }
        return false, false;
    }
    if first != "lean" && first != "check" { return false, false; }
    guard set_str(out.cmd, first) else { return false, false; }
    i = i + 1;
    for step in argc {
        if i >= argc { break; }
        let a = read_arg(i, cur);
        let took, ok = parse_flag_with_val(a, i, argc, buf, out);
        if !ok { return false, false; }
        if took { i = i + 2; continue; }
        if a == "--strict" { out.strict = true; i = i + 1; continue; }
        if a == "--follow-imports" { out.follow_imports = true; i = i + 1; continue; }
        if a == "--bounded-loops" { out.bounded_loops = true; i = i + 1; continue; }
        if a == "--io" { out.allow_io = true; i = i + 1; continue; }
        if a.len > 0 && a[0] == '-' { return false, false; }
        if out.in_path.len == 0 {
            guard set_str(out.in_path, a) else { return false, false; }
            i = i + 1;
            continue;
        }
        return false, false;
    }
    if out.cmd[..] == "check" && (out.out_path.len > 0 || out.ns.len > 0 || out.bounded_loops) {
        write_stderr("hiss: error: -o, --namespace, and --bounded-loops are only valid for 'lean'\n");
        return false, false;
    }
    return out.in_path.len > 0, false;
}

fn make_opts(args: const CliArgs&, opts: hiss::EmitOptions&) -> bool {
    opts = hiss::default_emit_options();
    guard set_str(opts.ns, args.ns[..]) else { return false; }
    guard set_str(opts.fn_filter, args.fn_filter[..]) else { return false; }
    guard set_str(opts.root_dir, args.root_dir[..]) else { return false; }
    guard set_str(opts.pkg_map, args.pkg_map[..]) else { return false; }
    opts.debug_mode = args.debug_mode;
    opts.follow_imports = args.follow_imports;
    opts.bounded_loops = args.bounded_loops;
    opts.allow_io = args.allow_io;
    return true;
}

fn run_lean(args: const CliArgs&) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    var opts = hiss::default_emit_options();
    if !make_opts(args, opts) { exit(2); }
    let r = hiss::lean_of_file_run(args.in_path[..], opts, out, diags);
    if diags.len > 0 {
        write_stderr(diags[..]);
    }
    if !r.io_ok { exit(2); }
    if args.out_path.len > 0 {
        if !write_file(args.out_path[..], out[..]) {
            write_stderr(args.out_path[..]);
            write_stderr(": error: failed to write output file\n");
            exit(2);
        }
    } else {
        print(out[..]);
    }
    write_summary(r);
    if r.has_errors || (args.strict && !r.all_translated) { exit(1); }
}

fn write_summary(r: const hiss::RunResult&) {
    var line: u8[>..] = [];
    hiss::write_run_summary(r, line);
    write_stderr(line[..]);
}

fn run_check(args: const CliArgs&) {
    var report: u8[>..] = [];
    var opts = hiss::default_emit_options();
    if !make_opts(args, opts) { exit(2); }
    let r = hiss::check_file_run(args.in_path[..], opts, report);
    if !r.io_ok {
        write_stderr(report[..]);
        exit(2);
    }
    print(report[..]);
    write_summary(r);
    if r.has_errors || (args.strict && !r.all_translated) { exit(1); }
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
