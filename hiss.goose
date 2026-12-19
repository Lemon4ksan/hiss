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
import sema.aborts;
import emit.lean_fmt;
import emit.lean;

const VERSION: const u8[:] = "0.1.0"; // x-release-please-version

// Returns the current semantic version string of hiss.
fn version() -> const u8[:] {
    return VERSION;
}

// Translates an in-memory Goose source string into a Lean 4 module.
// Returns true when every function translated cleanly; false if any were skipped.
fn lean_of_source(
    path:  const u8[:],
    src:   const u8[:],
    ns:    const u8[:],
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
    var cfg = default_config();
    build_hir(cdb, cfg);

    var plans:        FnPlan[>..] = [];
    var callees:      i32[>..]    = [];
    var cond_callees: i32[>..]    = [];
    var topo:         i32[>..]    = [];
    var st = AnalysisState {
        plans:        plans,
        callees:      callees,
        cond_callees: cond_callees,
        topo:         topo,
    };
    analyze_functions(cdb, st);
    return emit_lean_module(cdb, st, VERSION, norm_path[..], ns, out, diags);
}

// Translates a Goose source file on disk into a Lean 4 module.
// Returns (io_ok, all_translated).
fn lean_of_file(
    path:  const u8[:],
    ns:    const u8[:],
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> bool, bool {
    var src: u8[>..] = [];
    guard read_file(path, src) else {
        diags.clear();
        diags.append(path);
        diags.append(": error: failed to read file\n");
        return false, false;
    }
    let clean = lean_of_source(path, src[..], ns, out, diags);
    return true, clean;
}

// Reports translatable and skipped functions for a Goose source file on disk.
// Returns (io_ok, all_translated).
fn check_file(path: const u8[:], report: u8[>..]&) -> bool, bool {
    report.clear();
    var src: u8[>..] = [];
    guard read_file(path, src) else {
        report.append(path);
        report.append(": error: failed to read file\n");
        return false, false;
    }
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
    add_source_text(cdb, norm_path[..], src[..], true);
    var cfg = default_config();
    build_hir(cdb, cfg);

    var plans:        FnPlan[>..] = [];
    var callees:      i32[>..]    = [];
    var cond_callees: i32[>..]    = [];
    var topo:         i32[>..]    = [];
    var st = AnalysisState {
        plans:        plans,
        callees:      callees,
        cond_callees: cond_callees,
        topo:         topo,
    };
    analyze_functions(cdb, st);

    var all_ok = true;
    for i in st.plans.len {
        let p = st.plans[i];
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
