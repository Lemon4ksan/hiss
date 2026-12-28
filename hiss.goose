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

const VERSION: const u8[:] = "0.7.3"; // x-release-please-version

// Returns the current semantic version string of hiss.
fn version() -> const u8[:] {
    return VERSION;
}

struct EmitOptions {
    ns:             u8[..128]  = [],
    fn_filter:      u8[..4096] = [],
    root_dir:       u8[..512]  = [],
    pkg_map:        u8[..4096] = [],
    cache_dir:      u8[..512]  = [],
    debug_mode:     bool       = false,
    follow_imports: bool       = false,
    bounded_loops:  bool       = false,
    allow_io:       bool       = false,
}

fn default_emit_options() -> EmitOptions {
    return EmitOptions { .. };
}

fn is_ident_byte(b: u8) -> bool {
    if b >= 'a' && b <= 'z' { return true; }
    if b >= 'A' && b <= 'Z' { return true; }
    if b >= '0' && b <= '9' { return true; }
    return b == '_';
}

fn subst_ty_ident(raw: const u8[:], param: const u8[:], arg: const u8[:], out: u8[>..]&) {
    out.clear();
    guard param.len > 0 else { out.append(raw); return; }
    var i: i64 = 0;
    for step in inc_i64(raw.len) {
        guard i < raw.len else { break; }
        let tail = raw[i..];
        let prev_ok = i == 0 || !is_ident_byte(raw[dec_i64(i)]);
        let match_p = prev_ok && param.len <= tail.len && tail[..param.len] == param;
        let next_pos = add_i64(i, param.len);
        let next_ok = next_pos >= raw.len || !is_ident_byte(raw[next_pos]);
        if match_p && next_ok {
            out.append(arg);
            i = next_pos;
        } else {
            out.push(raw[i]);
            i = inc_i64(i);
        }
    }
}

fn subst_ty_multi(
    db:     CompilerDb&,
    sp:     Span,
    pnames: const u8[..64][>..]&,
    atexts: const u8[..128][>..]&,
) -> Span {
    let raw = text_of(db, sp);
    guard raw.len > 0 && pnames.len > 0 else { return sp; }
    var cur: u8[>..] = [];
    cur.append(raw);
    var next: u8[>..] = [];
    var changed = false;
    for pi in pnames.len {
        guard pi < atexts.len else { break; }
        subst_ty_ident(cur[..], pnames[pi][..], atexts[pi][..], next);
        if next[..] != cur[..] { changed = true; }
        cur.clear();
        cur.append(next[..]);
    }
    if !changed { return sp; }
    return put_text_at(db, cur[..], sp.file_id, sp.line, sp.col);
}

fn append_mangle_seg(out: u8[..128]&, s: const u8[:]) {
    var prev_us = out.len > 0 && out[dec_i64(out.len)] == '_';
    for b in s {
        if out.len >= out.cap { break; }
        if (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') {
            out.push(b);
            prev_us = false;
        } else if !prev_us {
            out.push('_');
            prev_us = true;
        }
    }
    if out.len > 0 && out[dec_i64(out.len)] == '_' { out.pop(); }
}

fn build_mono_name(base: const u8[:], atexts: const u8[..128][>..]&, out: u8[..128]&) {
    out.clear();
    copy_bounded_str(out, strip_ns_prefix(base));
    if out.len < out.cap { out.push('_'); }
    if out.len < out.cap { out.push('_'); }
    for i in atexts.len {
        if i > 0 && out.len < out.cap { out.push('_'); }
        append_mangle_seg(out, atexts[i][..]);
    }
}

fn clone_chain_subst(
    db:     CompilerDb&,
    start:  i32,
    count:  i32,
    pnames: const u8[..64][>..]&,
    atexts: const u8[..128][>..]&,
    is_ty:  bool,
) -> i32, i32 {
    guard count > 0 && start >= 0 && start < db.nodes.len else { return 0, 0; }
    var head: i32 = -1;
    var tail: i32 = -1;
    var src = start;
    var out_c: i32 = 0;
    for step in count {
        guard src >= 0 && src < db.nodes.len else { break; }
        let sp = if is_ty { subst_ty_multi(db, db.nodes[src].span, pnames, atexts) } else { db.nodes[src].span };
        let asp = if is_ty { subst_ty_multi(db, db.nodes[src].aux_span, pnames, atexts) } else { db.nodes[src].aux_span };
        let nid = new_node(db, db.nodes[src].kind, sp);
        db.nodes[nid].aux_span = asp;
        db.nodes[nid].extra_flags = db.nodes[src].extra_flags;
        db.nodes[nid].flags = db.nodes[src].flags;
        db.nodes[nid].op_tok = db.nodes[src].op_tok;
        if head < 0 { head = nid; } else { db.nodes[tail].next = nid; }
        tail = nid;
        out_c = inc_i32(out_c);
        src = db.nodes[src].next;
    }
    return if head >= 0 { head } else { 0 }, out_c;
}

fn clone_default_call_subst(
    db:     CompilerDb&,
    src_id: i32,
    pnames: const u8[..64][>..]&,
    atexts: const u8[..128][>..]&,
) -> i32 {
    let raw_sp = db.nodes[src_id].span;
    let raw_nm = trim_ascii_ws(text_of(db, raw_sp));
    let ga = db.nodes[src_id].gen_start;
    let src_ty_sp = if db.nodes[src_id].gen_count >= 1 && ga >= 0 && ga < db.nodes.len {
        db.nodes[ga].span
    } else if trim_ascii_ws(text_of(db, db.nodes[src_id].aux_span)).len > 0
        && slice_find(text_of(db, db.nodes[src_id].aux_span), "default<") < 0 {
        db.nodes[src_id].aux_span
    } else if slice_starts_with(raw_nm, "default<") && slice_ends_with(raw_nm, ">()") && raw_nm.len > 11 {
        put_text_at(db, raw_nm[8..sub_i64(raw_nm.len, 3)], raw_sp.file_id, raw_sp.line, raw_sp.col)
    } else {
        db.nodes[src_id].aux_span
    };
    let ty_sp = subst_ty_multi(db, src_ty_sp, pnames, atexts);
    let ty_txt = trim_ascii_ws(text_of(db, ty_sp));
    var full: u8[>..] = [];
    full.append("default<");
    full.append(ty_txt);
    full.append(">()");
    let fsp = put_text_at(db, full[..], raw_sp.file_id, raw_sp.line, raw_sp.col);
    let nid = new_node(db, AstKind.Ident, fsp);
    db.nodes[nid].aux_span = ty_sp;
    return nid;
}

fn is_default_generic_node(db: const CompilerDb&, src_id: i32) -> bool {
    let sk = db.nodes[src_id].kind;
    let nm = trim_ascii_ws(text_of(db, db.nodes[src_id].span));
    if sk == AstKind.CallExpr && nm == "default" && db.nodes[src_id].gen_count == 1 && db.nodes[src_id].first < 0 {
        return true;
    }
    return sk == AstKind.Ident && slice_starts_with(nm, "default<") && slice_ends_with(nm, ">()") && nm.len > 11;
}

recursive fn clone_subtree_subst(
    db:        CompilerDb&,
    src_id:    i32,
    parent_id: i32,
    pnames:    const u8[..64][>..]&,
    atexts:    const u8[..128][>..]&,
    depth:     i32,
) -> i32 {
    guard src_id >= 0 && src_id < db.nodes.len && depth < 64 else { return -1; }
    let sk = db.nodes[src_id].kind;
    if is_default_generic_node(db, src_id) {
        let did = clone_default_call_subst(db, src_id, pnames, atexts);
        db.nodes[did].parent = parent_id;
        return did;
    }
    var sp = db.nodes[src_id].span;
    var asp = db.nodes[src_id].aux_span;
    if sk == AstKind.ParamDecl || sk == AstKind.LetDecl || sk == AstKind.CastExpr || sk == AstKind.FnDecl {
        asp = subst_ty_multi(db, asp, pnames, atexts);
    } else if sk == AstKind.StructLit {
        sp = subst_ty_multi(db, sp, pnames, atexts);
    }
    let nid = new_node(db, sk, sp);
    db.nodes[nid].val_type = db.nodes[src_id].val_type;
    db.nodes[nid].ty_kind = TyKind.Unknown;
    db.nodes[nid].elem_ty = TyKind.Unknown;
    db.nodes[nid].coerce_ty = TyKind.Unknown;
    db.nodes[nid].cast_mode = db.nodes[src_id].cast_mode;
    db.nodes[nid].op_tok = db.nodes[src_id].op_tok;
    db.nodes[nid].flags = db.nodes[src_id].flags;
    db.nodes[nid].extra_flags = db.nodes[src_id].extra_flags;
    db.nodes[nid].mod_flags = db.nodes[src_id].mod_flags;
    db.nodes[nid].end_line = db.nodes[src_id].end_line;
    db.nodes[nid].const_val = db.nodes[src_id].const_val;
    db.nodes[nid].has_const = db.nodes[src_id].has_const;
    db.nodes[nid].decl_ns_span = db.nodes[src_id].decl_ns_span;
    db.nodes[nid].aux_span = asp;
    db.nodes[nid].parent = parent_id;
    let gs, gc = clone_chain_subst(db, db.nodes[src_id].gen_start, db.nodes[src_id].gen_count, pnames, atexts, true);
    db.nodes[nid].gen_start = gs;
    db.nodes[nid].gen_count = gc;
    let rs, rc = clone_chain_subst(db, db.nodes[src_id].ret_start, db.nodes[src_id].ret_count, pnames, atexts, true);
    db.nodes[nid].ret_start = rs;
    db.nodes[nid].ret_count = rc;
    let es, ec = clone_chain_subst(db, db.nodes[src_id].extra_start, db.nodes[src_id].extra_count, pnames, atexts, sk == AstKind.ForStmt);
    db.nodes[nid].extra_start = es;
    db.nodes[nid].extra_count = ec;
    var ch = db.nodes[src_id].first;
    for step in db.nodes.len {
        guard ch >= 0 && ch < db.nodes.len else { break; }
        let nxt_ch = db.nodes[ch].next;
        let cloned_ch = clone_subtree_subst(db, ch, nid, pnames, atexts, inc_i32(depth));
        if cloned_ch >= 0 { append_child(db, nid, cloned_ch); }
        ch = nxt_ch;
    }
    return nid;
}

fn find_template_fn(db: const CompilerDb&, call_n: i32) -> i32 {
    let raw = trim_ascii_ws(text_of(db, db.nodes[call_n].span));
    let fid = db.nodes[call_n].span.file_id;
    let argc = count_call_args(db, call_n);
    var resolved: u8[>..] = [];
    let lookup = if resolve_ns_alias_dyn(db, fid, raw, resolved) { resolved[..] } else { raw };
    let sym = find_symbol(db, lookup);
    var cur = sym;
    for step in inc_i32(db.symbols.len as i32) {
        guard cur >= 0 && cur < db.symbols.len else { break; }
        if db.symbols[cur].kind == SymKind.FnSym {
            let fn_n = db.symbols[cur].decl_node;
            if fn_n >= 0 && fn_n < db.nodes.len && db.nodes[fn_n].gen_count > 0
                && fn_accepts_argc(db, fn_n, argc) {
                return fn_n;
            }
        }
        let nxt = db.symbols[cur].next_overload;
        guard nxt > cur else { break; }
        cur = nxt;
    }
    for i in db.symbols.len {
        if db.symbols[i].kind != SymKind.FnSym { continue; }
        if sym_matches_name(db, i as i32, lookup) {
            let fn_n = db.symbols[i].decl_node;
            if fn_n >= 0 && fn_n < db.nodes.len && db.nodes[fn_n].gen_count > 0
                && fn_accepts_argc(db, fn_n, argc) {
                return fn_n;
            }
        }
    }
    return -1;
}

fn find_mono_entry(names: const u8[..128][>..]&, target: const u8[:]) -> i32 {
    for i in names.len {
        if names[i][..] == target { return i as i32; }
    }
    return -1;
}

fn register_mono_clone(
    db:        CompilerDb&,
    tmpl_fn:   i32,
    mono_name: const u8[:],
    pnames:    const u8[..64][>..]&,
    atexts:    const u8[..128][>..]&,
) -> i32, i32 {
    let mod_id = db.nodes[tmpl_fn].parent;
    let clone_id = clone_subtree_subst(db, tmpl_fn, mod_id, pnames, atexts, 0);
    guard clone_id >= 0 else { return -1, -1; }
    let msp = put_text_at(db, mono_name, db.nodes[tmpl_fn].span.file_id, db.nodes[tmpl_fn].span.line, db.nodes[tmpl_fn].span.col);
    db.nodes[clone_id].span = msp;
    db.nodes[clone_id].flags = db.nodes[clone_id].flags & (255 ^ FN_FLAG_GENERIC);
    db.nodes[clone_id].mod_flags = db.nodes[clone_id].mod_flags & (65535 ^ FN_MOD_GENERIC);
    db.nodes[clone_id].gen_start = 0;
    db.nodes[clone_id].gen_count = 0;
    let fid = db.nodes[tmpl_fn].span.file_id;
    let ns = if fid >= 0 && fid < db.files.len { trim_ascii_ws(text_of(db, db.files[fid].ns_span)) } else { "" };
    var qbuf: u8[>..] = [];
    if ns.len > 0 {
        qbuf.append(ns);
        qbuf.append("::");
    }
    qbuf.append(mono_name);
    let qsp = put_text_at(db, qbuf[..], fid, msp.line, msp.col);
    let sym_id = add_symbol(db, Symbol {
        kind:      SymKind.FnSym,
        name_span: msp,
        qual_span: qsp,
        type_span: db.nodes[clone_id].aux_span,
        decl_node: clone_id,
        mod_flags: db.nodes[clone_id].mod_flags,
        span:      msp,
        ..
    });
    db.nodes[clone_id].ref_sym = sym_id;
    if mod_id >= 0 && mod_id < db.nodes.len {
        append_child(db, mod_id, clone_id);
    }
    return clone_id, sym_id;
}

fn collect_gen_param_names(db: const CompilerDb&, tmpl_fn: i32, out: u8[..64][>..]&) {
    out.clear();
    var gp = db.nodes[tmpl_fn].gen_start;
    for step in db.nodes[tmpl_fn].gen_count {
        guard gp >= 0 && gp < db.nodes.len else { break; }
        var b: u8[..64] = [];
        copy_bounded_str(b, trim_ascii_ws(text_of(db, db.nodes[gp].span)));
        out.push(b);
        gp = db.nodes[gp].next;
    }
}

fn collect_gen_arg_texts(db: const CompilerDb&, call_n: i32, out: u8[..128][>..]&) {
    out.clear();
    var ga = db.nodes[call_n].gen_start;
    for step in db.nodes[call_n].gen_count {
        guard ga >= 0 && ga < db.nodes.len else { break; }
        var b: u8[..128] = [];
        copy_bounded_str(b, trim_ascii_ws(text_of(db, db.nodes[ga].span)));
        out.push(b);
        ga = db.nodes[ga].next;
    }
}

fn count_tmpl_insts(tmpls: const i32[>..]&, tmpl_fn: i32) -> i32 {
    var c: i32 = 0;
    for x in tmpls {
        if x == tmpl_fn { c = inc_i32(c); }
    }
    return c;
}

fn specialize_call_site(
    db:             CompilerDb&,
    call_n:         i32,
    mono_names:     u8[..128][>..]&,
    mono_nodes:     i32[>..]&,
    mono_syms:      i32[>..]&,
    mono_templates: i32[>..]&,
) {
    let cname = trim_ascii_ws(text_of(db, db.nodes[call_n].span));
    if cname == "default" || is_scalar_builtin_name(cname) { return; }
    let tmpl_fn = find_template_fn(db, call_n);
    guard tmpl_fn >= 0 && db.nodes[tmpl_fn].gen_count == db.nodes[call_n].gen_count else { return; }
    var pnames: u8[..64][>..]  = [];
    var atexts: u8[..128][>..] = [];
    collect_gen_param_names(db, tmpl_fn, pnames);
    collect_gen_arg_texts(db, call_n, atexts);
    guard pnames.len > 0 && pnames.len == atexts.len else { return; }
    var mname: u8[..128] = [];
    build_mono_name(trim_ascii_ws(text_of(db, db.nodes[tmpl_fn].span)), atexts, mname);
    let existing = find_mono_entry(mono_names, mname[..]);
    var clone_sym: i32 = -1;
    if existing >= 0 {
        clone_sym = mono_syms[existing];
    } else {
        if count_tmpl_insts(mono_templates, tmpl_fn) >= 16 {
            record_diag(db, db.nodes[call_n].span, "generic instantiation limit exceeded (16)");
            return;
        }
        let cid, csym = register_mono_clone(db, tmpl_fn, mname[..], pnames, atexts);
        guard cid >= 0 else { return; }
        mono_names.push(mname);
        mono_nodes.push(cid);
        mono_syms.push(csym);
        mono_templates.push(tmpl_fn);
        clone_sym = csym;
    }
    let msp = put_text_at(db, mname[..], db.nodes[call_n].span.file_id, db.nodes[call_n].span.line, db.nodes[call_n].span.col);
    db.nodes[call_n].span = msp;
    db.nodes[call_n].ref_sym = clone_sym;
    db.nodes[call_n].gen_start = 0;
    db.nodes[call_n].gen_count = 0;
}

fn try_specialize_single_byte_buf_fn(db: CompilerDb&, fn_n: i32) -> bool {
    guard db.nodes[fn_n].gen_count == 1 else { return false; }
    let mflags = db.nodes[fn_n].mod_flags;
    guard (mflags & FN_MOD_EXTERN) == 0 else { return false; }
    let gp = db.nodes[fn_n].gen_start;
    guard gp >= 0 && gp < db.nodes.len && db.nodes[gp].extra_flags == 0 else { return false; }
    let gname = trim_ascii_ws(text_of(db, db.nodes[gp].span));
    guard gname.len > 0 else { return false; }
    var probe: u8[>..] = [];
    let ret_raw = trim_ascii_ws(text_of(db, db.nodes[fn_n].aux_span));
    subst_ty_ident(ret_raw, gname, "__X__", probe);
    if probe[..] != ret_raw { return false; }
    var target_p:  i32      = -1;
    var target_nm: u8[..64] = [];
    var matches:   i32      = 0;
    var child = db.nodes[fn_n].first;
    var body: i32 = -1;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let pt = trim_ascii_ws(text_of(db, db.nodes[child].aux_span));
            var want: u8[..80] = [];
            copy_bounded_str(want, gname);
            if want.len < want.cap { want.push('&'); }
            if pt == want[..] {
                target_p = child;
                copy_bounded_str(target_nm, trim_ascii_ws(text_of(db, db.nodes[child].span)));
                matches = inc_i32(matches);
            } else {
                subst_ty_ident(pt, gname, "__X__", probe);
                if probe[..] != pt { return false; }
            }
        } else if db.nodes[child].kind == AstKind.Block {
            body = child;
        }
        child = db.nodes[child].next;
    }
    guard target_p >= 0 && matches == 1 && body >= 0 else { return false; }
    var uses_buf_method = false;
    var cur = body;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.UfcsCallExpr && is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[cur].span))) {
            let recv = db.nodes[cur].first;
            if recv >= 0 && db.nodes[recv].kind == AstKind.Ident
                && trim_ascii_ws(text_of(db, db.nodes[recv].span)) == target_nm[..] {
                uses_buf_method = true;
            }
        }
        cur = advance_preorder(db, body, cur);
    }
    guard uses_buf_method else { return false; }
    db.nodes[target_p].aux_span = put_text_at(db, "u8[>..]&", db.nodes[target_p].aux_span.file_id, db.nodes[target_p].aux_span.line, db.nodes[target_p].aux_span.col);
    db.nodes[fn_n].flags = db.nodes[fn_n].flags & (255 ^ FN_FLAG_GENERIC);
    db.nodes[fn_n].mod_flags = db.nodes[fn_n].mod_flags & (65535 ^ FN_MOD_GENERIC);
    db.nodes[fn_n].gen_start = 0;
    db.nodes[fn_n].gen_count = 0;
    return true;
}

fn monomorphize_generics(db: CompilerDb&, mono_templates: i32[>..]&, mono_nodes: i32[>..]&) {
    var mono_names: u8[..128][>..] = [];
    var mono_syms:  i32[>..]       = [];
    var fns:        i32[>..]       = [];
    for round in 16 {
        let before = mono_nodes.len;
        fns.clear();
        for fi in db.files.len {
            let mod_id = db.files[fi].root_node;
            guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
            var cur = db.nodes[mod_id].first;
            for step in db.nodes.len {
                guard cur >= 0 && cur < db.nodes.len else { break; }
                if db.nodes[cur].kind == AstKind.FnDecl && db.nodes[cur].gen_count == 0 {
                    fns.push(cur);
                }
                cur = db.nodes[cur].next;
            }
        }
        for fn_n in fns {
            var cur = fn_n;
            for step in db.nodes.len {
                guard cur >= 0 && cur < db.nodes.len else { break; }
                let k = db.nodes[cur].kind;
                if (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && db.nodes[cur].gen_count > 0 {
                    specialize_call_site(db, cur, mono_names, mono_nodes, mono_syms, mono_templates);
                }
                cur = advance_preorder(db, fn_n, cur);
            }
        }
        if mono_nodes.len == before { break; }
    }
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FnDecl && db.nodes[cur].gen_count == 1 {
                if !i32_in_slice(mono_templates[..], cur) {
                    let _ = try_specialize_single_byte_buf_fn(db, cur);
                }
            }
            cur = db.nodes[cur].next;
        }
    }
}

fn is_import_diag_msg(msg: const u8[:]) -> bool {
    return slice_starts_with(msg, "imported module not found") || msg == "circular import cycle detected";
}

fn emit_frontend_diag(db: const CompilerDb&, node_id: i32, out: u8[>..]&) -> bool {
    let sp = db.nodes[node_id].span;
    let msg = text_of(db, db.nodes[node_id].aux_span);
    let fid = sp.file_id;
    let is_targ = fid >= 0 && fid < db.files.len && db.files[fid].is_target;
    let is_imp = is_import_diag_msg(msg);
    if !is_targ && is_imp {
        return false;
    }
    let fatal = is_targ && !is_imp;
    out.append(file_path_of(db, fid));
    out.append(":");
    format_int(out, sp.line);
    out.append(":");
    format_int(out, sp.col);
    out.append(if fatal { ": hiss: error: " } else { ": hiss: warning: " });
    out.append(msg);
    out.append("\n");
    return fatal;
}

fn format_frontend_diags(db: const CompilerDb&, out: u8[>..]&) -> bool {
    var has_err = false;
    for i in db.nodes.len {
        let k = db.nodes[i].kind;
        if k == AstKind.DiagNote {
            if emit_frontend_diag(db, i as i32, out) {
                has_err = true;
            }
        } else if k == AstKind.UnresolvedHazard {
            let p = db.nodes[i].parent;
            if p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.Module {
                if emit_frontend_diag(db, i as i32, out) {
                    has_err = true;
                }
            }
        }
    }
    return has_err;
}

fn prepare_and_analyze_db(
    cdb:  CompilerDb&,
    opts: const EmitOptions&,
    st:   AnalysisState&,
) -> bool {
    var cfg = default_config();
    cfg.debug_mode = opts.debug_mode;
    cfg.follow_imports = opts.follow_imports;
    cfg.bounded_loops = opts.bounded_loops;
    build_hir(cdb, cfg);
    var mono_templates: i32[>..] = [];
    var mono_nodes:     i32[>..] = [];
    monomorphize_generics(cdb, mono_templates, mono_nodes);
    type_check_all_functions(cdb);
    classify_consts(cdb, opts.debug_mode);
    analyze_functions_mono(cdb, st, opts.fn_filter[..], mono_templates[..], mono_nodes[..]);
    settle_emit_skips(cdb, st);
    return !config_has_overflow(cfg);
}

// What translating or checking a file found. all_translated: nothing left
// out, no function and no other declaration, which --strict requires.
// has_errors: the source has an error (a declaration hiss does not parse,
// say), which the CLI exits 1 on; a skipped function is none. The counts
// are what the CLI's summary line says (write_run_summary).
struct RunResult {
    io_ok:          bool = false,
    all_translated: bool = false,
    has_errors:     bool = false,
    fns:            i32  = 0,
    fns_translated: i32  = 0,
    // Of those translated, the extern fns declared opaque.
    fns_opaque: i32 = 0,
    // Extern fns whose calls are a Hiss builtin: not declared, not left out.
    builtin_externs: i32 = 0,
    structs_left:    i32 = 0,
    enums_left:      i32 = 0,
    aliases_left:    i32 = 0,
    consts_left:     i32 = 0,
    globals_left:    i32 = 0,
}

// Counts the functions selected and translated, and the declarations left
// out by kind (collect_decl_skips), into `r`. An extern fn declared opaque
// is a function translated, one skipped (with effects, without --io) a
// function left out, and one whose calls are a Hiss builtin is counted on
// its own.
fn tally_run(db: const CompilerDb&, st: const AnalysisState&, decls: const DeclSkip[:], r: RunResult&) {
    for i in st.plans.len {
        if st.plans[i].builtin_extern { r.builtin_externs = inc_i32(r.builtin_externs); }
        guard st.plans[i].selected else { continue; }
        r.fns = inc_i32(r.fns);
        guard !st.plans[i].skipped else { continue; }
        r.fns_translated = inc_i32(r.fns_translated);
        if is_extern_fn(db, st.plans[i].fn_node) { r.fns_opaque = inc_i32(r.fns_opaque); }
    }
    for d in decls {
        let k = d.kind[..];
        if k == "struct" { r.structs_left = inc_i32(r.structs_left); }
        else if k == "enum" { r.enums_left = inc_i32(r.enums_left); }
        else if k == "type" { r.aliases_left = inc_i32(r.aliases_left); }
        else if k == "var" { r.globals_left = inc_i32(r.globals_left); }
        else { r.consts_left = inc_i32(r.consts_left); }
    }
}

fn append_left_count(out: u8[>..]&, n: i32, one: const u8[:], many: const u8[:], parts: i32&) {
    guard n > 0 else { return; }
    out.append(if parts == 0 { "; left out " } else { ", " });
    format_int(out, n);
    out.append(" ");
    out.append(if n == 1 { one } else { many });
    parts = inc_i32(parts);
}

// The line the CLI writes last on stderr for `hiss lean` and `hiss check`:
// "hiss: translated 3 of 8 functions; left out 5 functions, 1 struct, 1
// type alias, 1 global", or "...; nothing left out". Extern fns declared
// opaque are named among those translated, "(2 opaque externs)", and those
// written as a builtin at the end, "; 1 builtin extern fn".
fn write_run_summary(r: const RunResult&, out: u8[>..]&) {
    out.append("hiss: translated ");
    format_int(out, r.fns_translated);
    out.append(" of ");
    format_int(out, r.fns);
    out.append(if r.fns == 1 { " function" } else { " functions" });
    if r.fns_opaque > 0 {
        out.append(" (");
        format_int(out, r.fns_opaque);
        out.append(if r.fns_opaque == 1 { " opaque extern)" } else { " opaque externs)" });
    }
    var parts: i32 = 0;
    append_left_count(out, sub_i32(r.fns, r.fns_translated), "function", "functions", parts);
    append_left_count(out, r.structs_left, "struct", "structs", parts);
    append_left_count(out, r.enums_left, "enum", "enums", parts);
    append_left_count(out, r.aliases_left, "type alias", "type aliases", parts);
    append_left_count(out, r.consts_left, "constant", "constants", parts);
    append_left_count(out, r.globals_left, "global", "globals", parts);
    if parts == 0 { out.append("; nothing left out"); }
    if r.builtin_externs > 0 {
        out.append("; ");
        format_int(out, r.builtin_externs);
        out.append(if r.builtin_externs == 1 { " builtin extern fn" } else { " builtin extern fns" });
    }
    out.append("\n");
}

fn run_pipeline_on_db(
    cdb:       CompilerDb&,
    opts:      const EmitOptions&,
    norm_path: const u8[:],
    out:       u8[>..]&,
    diags:     u8[>..]&,
) -> RunResult {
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
        allow_io:      opts.allow_io,
    };
    let cfg_ok = prepare_and_analyze_db(cdb, opts, st);
    var decls: DeclSkip[>..] = [];
    collect_decl_skips(cdb, st, decls);
    let clean = emit_lean_module(cdb, st, decls[..], VERSION, norm_path, opts.ns[..], out, diags);
    let has_fe_err = format_frontend_diags(cdb, diags);
    if !cfg_ok { diags.append("hiss: warning: config buffer overflow\n"); }
    var r = RunResult { io_ok: true, all_translated: clean && !has_fe_err && cfg_ok, has_errors: has_fe_err, .. };
    tally_run(cdb, st, decls[..], r);
    return r;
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
    let r = run_pipeline_on_db(cdb, opts, norm_path[..], out, diags);
    return r.all_translated;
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
    guard copy_bounded_str_checked(opts.ns, ns) else {
        diags.clear();
        diags.append("hiss: error: namespace exceeds 128-byte buffer\n");
        return false;
    }
    return lean_of_source_opts(path, src, opts, out, diags);
}

fn allow_name_parts(allow: u8[..64][>..]&, name: const u8[:]) {
    guard name.len > 0 else { return; }
    push_umbrella_allow(allow, name);
    var first_us: i64 = -1;
    for i in name.len {
        if name[i] == '_' { first_us = i; break; }
    }
    if first_us > 0 {
        push_umbrella_allow(allow, name[..first_us]);
        if inc_i64(first_us) < name.len {
            let tail = name[inc_i64(first_us)..];
            push_umbrella_allow(allow, tail);
            let sub, _, has_us = split_at_str(tail, "_");
            if has_us && sub.len > 0 {
                push_umbrella_allow(allow, sub);
            }
        }
    }
}

fn collect_umbrella_allow(db: const CompilerDb&, fid: i32, allow: u8[..64][>..]&) {
    guard fid >= 0 && fid < db.files.len else { return; }
    let disp = text_of(db, db.files[fid].path_span);
    let top_dir, _, has_slash = split_at_str(disp, "/");
    if has_slash && top_dir.len > 0 {
        push_umbrella_allow(allow, top_dir);
    }
    allow_name_parts(allow, trim_ascii_ws(text_of(db, db.files[fid].ns_span)));
    let mod_id = db.files[fid].root_node;
    guard mod_id >= 0 && mod_id < db.nodes.len else { return; }
    var child = db.nodes[mod_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let k = db.nodes[child].kind;
        if k == AstKind.Namespace && db.nodes[child].aux_span.len > 0 {
            allow_name_parts(allow, trim_ascii_ws(text_of(db, db.nodes[child].span)));
            allow_name_parts(allow, trim_ascii_ws(text_of(db, db.nodes[child].aux_span)));
        } else if k == AstKind.Import {
            let imp = trim_ascii_ws(text_of(db, db.nodes[child].span));
            let first_seg, _, _ = split_at_str(imp, ".");
            if first_seg.len > 0 && !is_stdlib_import(first_seg) {
                push_umbrella_allow(allow, first_seg);
            }
        }
        child = db.nodes[child].next;
    }
}

fn preload_pkg_from_name(db: CompilerDb&, root_dir: const u8[:], name: const u8[:]) {
    guard name.len > 0 else { return; }
    try_preload_named_mod(db, root_dir, name);
    var last_dash: i64 = -1;
    var first_us:  i64 = -1;
    for i in name.len {
        if name[i] == '-' { last_dash = i; }
        if name[i] == '_' && first_us < 0 { first_us = i; }
    }
    if last_dash >= 0 && inc_i64(last_dash) < name.len {
        try_preload_named_mod_kind(db, root_dir, name[inc_i64(last_dash)..], true);
    }
    if first_us > 0 {
        try_preload_named_mod_kind(db, root_dir, name[..first_us], true);
    }
}

fn preload_target_alias_aggregators(db: CompilerDb&, root_dir: const u8[:], fid: i32) {
    var root_nm: u8[..128] = [];
    copy_bounded_str(root_nm, base_name_of_path(root_dir));
    preload_pkg_from_name(db, root_dir, root_nm[..]);
    guard fid >= 0 && fid < db.files.len else { return; }
    var ns_buf: u8[..128] = [];
    copy_bounded_str(ns_buf, trim_ascii_ws(text_of(db, db.files[fid].ns_span)));
    preload_pkg_from_name(db, root_dir, ns_buf[..]);
    let mod_id = db.files[fid].root_node;
    guard mod_id >= 0 && mod_id < db.nodes.len else { return; }
    var child = db.nodes[mod_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.Namespace && db.nodes[child].aux_span.len > 0 {
            var a_buf: u8[..128] = [];
            var t_buf: u8[..128] = [];
            copy_bounded_str(a_buf, trim_ascii_ws(text_of(db, db.nodes[child].span)));
            copy_bounded_str(t_buf, trim_ascii_ws(text_of(db, db.nodes[child].aux_span)));
            preload_pkg_from_name(db, root_dir, a_buf[..]);
            preload_pkg_from_name(db, root_dir, t_buf[..]);
        }
        child = db.nodes[child].next;
    }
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
    copy_bounded_str(cfg.pkg_map, opts.pkg_map[..]);
    copy_bounded_str(cfg.cache_dir, opts.cache_dir[..]);
    var root_buf: u8[>..] = [];
    if opts.root_dir.len > 0 {
        norm_dir_clean(opts.root_dir[..], root_buf);
    } else {
        norm_dir_clean(dir_of_path(norm_path[..]), root_buf);
    }
    let fid = load_and_parse_file(cdb, root_buf[..], norm_path[..], true);
    guard fid >= 0 else { return false; }
    preload_target_pkg_aggregators(cdb, root_buf[..], norm_path[..]);
    preload_target_alias_aggregators(cdb, root_buf[..], fid);
    var pkgs:  DeclaredPkg[>..] = [];
    var allow: u8[..64][>..]    = [];
    populate_pkg_map_entries(opts.pkg_map[..], pkgs);
    collect_umbrella_allow(cdb, fid, allow);
    var env = ImportEnv {
        root_dir:       root_buf[..],
        pkg_map:        cfg.pkg_map[..],
        cache_dir:      cfg.cache_dir[..],
        pkgs:           pkgs,
        umbrella_allow: allow,
    };
    let initial_count = cdb.files.len;
    for i in initial_count {
        collect_sourced_pkgs_in_file(cdb, env, i as i32);
    }
    for i in initial_count {
        visit_file_imports_env(cdb, cfg, env, i as i32);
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
    let r = lean_of_file_run(path, opts, out, diags);
    return r.io_ok, r.all_translated;
}

// Translates a Goose source file on disk with explicit options: what
// lean_of_file_opts returns, and whether the source has errors.
fn lean_of_file_run(
    path:  const u8[:],
    opts:  const EmitOptions&,
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> RunResult {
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
        return RunResult { .. };
    }
    return run_pipeline_on_db(cdb, opts, norm_path[..], out, diags);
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
    guard copy_bounded_str_checked(opts.ns, ns) else {
        diags.clear();
        diags.append("hiss: error: namespace exceeds 128-byte buffer\n");
        return false, false;
    }
    return lean_of_file_opts(path, opts, out, diags);
}

// Reports translatable and skipped functions for a Goose source file with options.
// Returns (io_ok, all_translated).
fn check_file_opts(path: const u8[:], opts: const EmitOptions&, report: u8[>..]&) -> bool, bool {
    let r = check_file_run(path, opts, report);
    return r.io_ok, r.all_translated;
}

// An extern fn, which has no body to translate: `opaque (pure)` or
// `opaque (io)`, declared opaque (emit/lean.goose write_extern_decl), or
// `builtin`, whose calls are a Hiss builtin; with its C symbol.
fn report_extern(cdb: const CompilerDb&, p: const FnPlan, name: const u8[:], report: u8[>..]&) {
    if p.builtin_extern {
        report.append("builtin ");
    } else {
        report.append(if p.uses_io { "opaque (io) " } else { "opaque (pure) " });
    }
    report.append(name);
    report.append(" = \"");
    report.append(extern_c_symbol(cdb, p.fn_node));
    report.append("\"");
    if p.builtin_extern {
        report.append(" (");
        report.append(lean_scalar_builtin_name(name));
        report.append(")");
    }
    report.append("\n");
}

// Reports translatable and skipped functions, then the other declarations
// left out: what check_file_opts returns, whether the source has errors,
// and the counts.
fn check_file_run(path: const u8[:], opts: const EmitOptions&, report: u8[>..]&) -> RunResult {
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
        return RunResult { .. };
    }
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
        allow_io:      opts.allow_io,
    };
    let cfg_ok = prepare_and_analyze_db(cdb, opts, st);
    let has_err = format_frontend_diags(cdb, report);
    var all_ok = cfg_ok && !has_err;
    for i in st.plans.len {
        let p = st.plans[i];
        let name = if p.mono_name.len > 0 { p.mono_name[..] } else { trim_ascii_ws(text_of(cdb, cdb.nodes[p.fn_node].span)) };
        if p.builtin_extern || (p.selected && !p.skipped && is_extern_fn(cdb, p.fn_node)) {
            report_extern(cdb, p, name, report);
            continue;
        }
        if !p.selected { continue; }
        if p.skipped {
            all_ok = false;
            report.append("skip ");
            report.append(name);
            report.append(": unsupported ");
            report.append(p.skip_reason[..]);
            report.append(" (");
            report.append(file_path_of(cdb, p.file_id));
            report.append(":");
            format_int(report, p.skip_line);
            report.append(":");
            format_int(report, p.skip_col);
            report.append(")\n");
        } else {
            report.append(if p.may_abort { "ok (abort) " } else { "ok (pure) " });
            report.append(name);
            report.append("\n");
        }
    }
    var decls: DeclSkip[>..] = [];
    collect_decl_skips(cdb, st, decls);
    write_check_decl_lines(cdb, decls[..], report);
    var r = RunResult { io_ok: true, all_translated: all_ok && decls.len == 0, has_errors: has_err, .. };
    tally_run(cdb, st, decls[..], r);
    return r;
}

// `hiss check`'s line for each declaration left out, after the functions':
// "skip struct Opt: unsupported field Opt.a: i64? (f.goose:1:15)".
fn write_check_decl_lines(db: const CompilerDb&, decls: const DeclSkip[:], report: u8[>..]&) {
    for d in decls {
        report.append("skip ");
        report.append(d.kind[..]);
        report.append(" ");
        report.append(trim_ascii_ws(text_of(db, d.name)));
        report.append(": unsupported ");
        report.append(d.reason[..]);
        report.append(" (");
        report.append(file_path_of(db, d.file_id));
        report.append(":");
        format_int(report, d.line);
        report.append(":");
        format_int(report, d.col);
        report.append(")\n");
    }
}

// Reports translatable and skipped functions for a Goose source file on disk.
fn check_file(path: const u8[:], report: u8[>..]&) -> bool, bool {
    var opts = default_emit_options();
    return check_file_opts(path, opts, report);
}
