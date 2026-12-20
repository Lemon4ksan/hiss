// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// hiss: Goose to Lean 4 translator and verification model generator.
namespace hiss;

import std;
import os;
import dictionary;
import model.db;
import config.loader;
import frontend.lexer;
import frontend.parser;
import frontend.imports;
import frontend.hir;
import sema.types;
import sema.aborts;
import emit.lean_fmt;
import emit.lean_ctrl;
import emit.lean;

const VERSION: const u8[:] = "0.4.1"; // x-release-please-version

// Returns the current semantic version string of hiss.
fn version() -> const u8[:] {
    return VERSION;
}

struct EmitOptions {
    ns:             u8[..128]  = [],
    fn_filter:      u8[..4096] = [],
    root_dir:       u8[..512]  = [],
    debug_mode:     bool       = false,
    follow_imports: bool       = false,
    bounded_loops:  bool       = false,
}

fn default_emit_options() -> EmitOptions {
    return EmitOptions { .. };
}

fn run_pipeline_on_db(
    cdb:       CompilerDb&,
    opts:      const EmitOptions&,
    norm_path: const u8[:],
    out:       u8[>..]&,
    diags:     u8[>..]&,
) -> bool {
    var cfg = default_config();
    cfg.debug_mode = opts.debug_mode;
    cfg.follow_imports = opts.follow_imports;
    cfg.bounded_loops = opts.bounded_loops;
    build_hir(cdb, cfg);
    type_check_all_functions(cdb);

    var plans:       FnPlan[>..] = [];
    var callees:     i32[>..]    = [];
    var topo:        i32[>..]    = [];
    var used_types:  i32[>..]    = [];
    var used_consts: i32[>..]    = [];
    var sym_to_plan: i32[>..]    = [];
    var node_abort:  u8[>..]     = [];
    var st = AnalysisState {
        plans:         plans,
        callees:       callees,
        topo:          topo,
        used_types:    used_types,
        used_consts:   used_consts,
        sym_to_plan:   sym_to_plan,
        node_abort:    node_abort,
        debug_mode:    opts.debug_mode,
        bounded_loops: opts.bounded_loops,
    };
    analyze_functions(cdb, st, opts.fn_filter[..]);
    return emit_lean_module(cdb, st, VERSION, norm_path, opts.ns[..], out, diags);
}

// Translates an in-memory Goose source string with explicit options.
fn lean_of_source_opts(
    path:  const u8[:],
    src:   const u8[:],
    opts:  const EmitOptions&,
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> bool {
    var files:   SourceFile[>..]   = [];
    var text:    u8[>..]           = [];
    var tokens:  Token[>..]        = [];
    var nodes:   AstNode[>..]      = [];
    var symbols: Symbol[>..]       = [];
    var funcs:   FunctionMeta[>..] = [];
    var sym_index = dictionary<u64, i32> {};
    var work: i32[>..<] = [];
    var cdb = CompilerDb {
        files:     files,
        text:      text,
        tokens:    tokens,
        nodes:     nodes,
        symbols:   symbols,
        funcs:     funcs,
        sym_index: sym_index,
        work:      work,
    };
    var norm_path: u8[>..] = [];
    norm_slashes(path, norm_path);
    add_source_text(cdb, norm_path[..], src, true);
    return run_pipeline_on_db(cdb, opts, norm_path[..], out, diags);
}

// Translates an in-memory Goose source string into a Lean 4 module (release mode).
fn lean_of_source(
    path:  const u8[:],
    src:   const u8[:],
    ns:    const u8[:],
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> bool {
    var opts = default_emit_options();
    copy_bounded_str(opts.ns, ns);
    return lean_of_source_opts(path, src, opts, out, diags);
}

fn load_file_into_db(
    cdb:       CompilerDb&,
    path:      const u8[:],
    opts:      const EmitOptions&,
    norm_path: u8[>..]&,
) -> bool {
    norm_slashes(path, norm_path);
    if !opts.follow_imports {
        var src: u8[>..] = [];
        guard read_file(path, src) else { return false; }
        add_source_text(cdb, norm_path[..], src[..], true);
        return true;
    }
    var cfg = default_config();
    cfg.follow_imports = true;
    var root_buf: u8[>..] = [];
    if opts.root_dir.len > 0 {
        norm_slashes(opts.root_dir[..], root_buf);
    } else {
        let dir = dir_of_path(norm_path[..]);
        root_buf.append(parent_of_dir(dir));
    }
    let fid = load_and_parse_file(cdb, root_buf[..], norm_path[..], true);
    guard fid >= 0 else { return false; }
    preload_target_pkg_aggregators(cdb, root_buf[..], norm_path[..]);
    let initial_count = cdb.files.len;
    for i in initial_count {
        visit_file_imports(cdb, cfg, root_buf[..], i as i32);
    }
    return true;
}

// Translates a Goose source file on disk with explicit options.
// Returns (io_ok, all_translated).
fn lean_of_file_opts(
    path:  const u8[:],
    opts:  const EmitOptions&,
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> bool, bool {
    var files:   SourceFile[>..]   = [];
    var text:    u8[>..]           = [];
    var tokens:  Token[>..]        = [];
    var nodes:   AstNode[>..]      = [];
    var symbols: Symbol[>..]       = [];
    var funcs:   FunctionMeta[>..] = [];
    var sym_index = dictionary<u64, i32> {};
    var work: i32[>..<] = [];
    var cdb = CompilerDb {
        files:     files,
        text:      text,
        tokens:    tokens,
        nodes:     nodes,
        symbols:   symbols,
        funcs:     funcs,
        sym_index: sym_index,
        work:      work,
    };
    var norm_path: u8[>..] = [];
    guard load_file_into_db(cdb, path, opts, norm_path) else {
        diags.clear();
        diags.append(path);
        diags.append(": error: failed to read file\n");
        return false, false;
    }
    let clean = run_pipeline_on_db(cdb, opts, norm_path[..], out, diags);
    return true, clean;
}

// Translates a Goose source file on disk into a Lean 4 module (release mode).
// Returns (io_ok, all_translated).
fn lean_of_file(
    path:  const u8[:],
    ns:    const u8[:],
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> bool, bool {
    var opts = default_emit_options();
    copy_bounded_str(opts.ns, ns);
    return lean_of_file_opts(path, opts, out, diags);
}

// Reports translatable and skipped functions for a Goose source file with options.
// Returns (io_ok, all_translated).
fn check_file_opts(path: const u8[:], opts: const EmitOptions&, report: u8[>..]&) -> bool, bool {
    report.clear();
    var files:   SourceFile[>..]   = [];
    var text:    u8[>..]           = [];
    var tokens:  Token[>..]        = [];
    var nodes:   AstNode[>..]      = [];
    var symbols: Symbol[>..]       = [];
    var funcs:   FunctionMeta[>..] = [];
    var sym_index = dictionary<u64, i32> {};
    var work: i32[>..<] = [];
    var cdb = CompilerDb {
        files:     files,
        text:      text,
        tokens:    tokens,
        nodes:     nodes,
        symbols:   symbols,
        funcs:     funcs,
        sym_index: sym_index,
        work:      work,
    };
    var norm_path: u8[>..] = [];
    guard load_file_into_db(cdb, path, opts, norm_path) else {
        report.append(path);
        report.append(": error: failed to read file\n");
        return false, false;
    }
    var cfg = default_config();
    cfg.debug_mode = opts.debug_mode;
    cfg.follow_imports = opts.follow_imports;
    cfg.bounded_loops = opts.bounded_loops;
    build_hir(cdb, cfg);
    type_check_all_functions(cdb);

    var plans:       FnPlan[>..] = [];
    var callees:     i32[>..]    = [];
    var topo:        i32[>..]    = [];
    var used_types:  i32[>..]    = [];
    var used_consts: i32[>..]    = [];
    var sym_to_plan: i32[>..]    = [];
    var node_abort:  u8[>..]     = [];
    var st = AnalysisState {
        plans:         plans,
        callees:       callees,
        topo:          topo,
        used_types:    used_types,
        used_consts:   used_consts,
        sym_to_plan:   sym_to_plan,
        node_abort:    node_abort,
        debug_mode:    opts.debug_mode,
        bounded_loops: opts.bounded_loops,
    };
    analyze_functions(cdb, st, opts.fn_filter[..]);

    var all_ok = true;
    for i in st.plans.len {
        let p = st.plans[i];
        if !p.selected { continue; }
        let name = trim_ascii_ws(text_of(cdb, cdb.nodes[p.fn_node].span));
        if p.skipped {
            all_ok = false;
            report.append("skip ");
            report.append(name);
            report.append(": unsupported ");
            report.append(p.skip_reason[..]);
            report.append("\n");
        } else {
            report.append(if p.may_abort { "ok (abort) " } else { "ok (pure) " });
            report.append(name);
            report.append("\n");
        }
    }
    return true, all_ok;
}

// Reports translatable and skipped functions for a Goose source file on disk.
fn check_file(path: const u8[:], report: u8[>..]&) -> bool, bool {
    var opts = default_emit_options();
    return check_file_opts(path, opts, report);
}
