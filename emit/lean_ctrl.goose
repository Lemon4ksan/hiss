// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Lean 4 expression emitter with implicit widening casts, debug-mode checks,
// and monadic statement hoisting for short-circuit / conditional abort safety.

import std;
import model.db;
import config.loader;
import sema.aborts;
import .lean_fmt;

struct EmitCtx {
    tmp_counter:   i32            = 0,
    ret_is_void:   bool           = false,
    ret_count:     i32            = 0,
    mut_ref_count: i32            = 0,
    mut_ref_names: u8[..64][..16] = [],
    in_abort_fn:   bool           = false,
    buf_overflow:  bool           = false,
}

fn fresh_tmp(ec: EmitCtx&, buf: u8[>..]&) {
    buf.clear();
    buf.append("_h");
    format_int(buf, ec.tmp_counter);
    ec.tmp_counter = inc_i32(ec.tmp_counter);
}

fn is_abort_callee_node(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    let idx = find_plan_by_node(db, st, node_id);
    guard idx >= 0 && idx < st.plans.len else { return false; }
    return st.plans[idx].may_abort;
}

fn write_coerced_wrap(out: u8[>..]&, coerce_ty: TyKind, inner: const u8[:]) {
    if coerce_ty != TyKind.Unknown && is_int_ty(coerce_ty) {
        out.append("(Hiss.cast ");
        out.append(inner);
        out.append(" : ");
        out.append(lean_ty_kind_name(coerce_ty));
        out.append(")");
        return;
    }
    out.append(inner);
}

fn write_expr_atom(db: const CompilerDb&, node_id: i32, out: u8[>..]&) {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if k == AstKind.IntLit {
        write_lean_int_lit(out, text_of(db, sp));
        return;
    }
    if k == AstKind.CharLit {
        format_int(out, decode_char_literal(text_of(db, sp)));
        return;
    }
    if k == AstKind.BoolLit {
        out.append(if db.nodes[node_id].const_val != 0 { "true" } else { "false" });
        return;
    }
    write_lean_ident(out, text_of(db, sp));
}

fn write_struct_lit_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    let sname = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let first_f = db.nodes[node_id].first;
    if first_f < 0 {
        out.append("({ } : ");
        write_lean_ident(out, sname);
        out.append(")");
        return;
    }
    out.append("({ ");
    var cur = first_f;
    var first = true;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.FieldDecl {
            if !first { out.append(", "); }
            write_lean_ident(out, text_of(db, db.nodes[cur].span));
            out.append(" := ");
            write_inline_expr(db, st, db.nodes[cur].first, out, false);
            first = false;
        }
        cur = db.nodes[cur].next;
    }
    out.append(" } : ");
    write_lean_ident(out, sname);
    out.append(")");
}

fn write_field_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let base = db.nodes[node_id].first;
    let fname = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    if base >= 0 && db.nodes[base].ty_kind == TyKind.Enum {
        write_lean_ident(out, text_of(db, db.nodes[base].span));
        out.append(".");
        write_lean_ident(out, fname);
        return;
    }
    if base >= 0 && (db.nodes[base].ty_kind == TyKind.ByteSlice || db.nodes[base].ty_kind == TyKind.ByteBuf) {
        if fname == "len" {
            if paren { out.append("("); }
            out.append("Hiss.len ");
            write_inline_expr(db, st, base, out, true);
            if paren { out.append(")"); }
            return;
        }
    }
    write_inline_expr(db, st, base, out, true);
    out.append(".");
    write_lean_ident(out, fname);
}

fn write_cast_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    let lhs = db.nodes[node_id].first;
    let target_name = lean_scalar_type(text_of(db, db.nodes[node_id].aux_span));
    let lk = if lhs >= 0 { db.nodes[lhs].kind } else { AstKind.Ident };
    if lk == AstKind.IntLit || lk == AstKind.CharLit {
        out.append("(");
        write_expr_atom(db, lhs, out);
        out.append(" : ");
        out.append(target_name);
        out.append(")");
        return;
    }
    if st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs {
        out.append("(← (Hiss.castChecked ");
        write_inline_expr(db, st, lhs, out, true);
        out.append(" : Res ");
        out.append(target_name);
        out.append("))");
        return;
    }
    out.append("(Hiss.cast ");
    write_inline_expr(db, st, lhs, out, true);
    out.append(" : ");
    out.append(target_name);
    out.append(")");
}

fn write_bin_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let op = db.nodes[node_id].op_tok;
    let lhs = db.nodes[node_id].first;
    let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    let dbg_fn = if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        debug_bin_helper(op)
    } else {
        ""
    };
    if dbg_fn.len > 0 {
        out.append("(← ");
        out.append(dbg_fn);
        out.append(" ");
        write_inline_expr(db, st, lhs, out, true);
        out.append(" ");
        write_inline_expr(db, st, rhs, out, true);
        out.append(")");
        return;
    }
    if op == TOK_DIV || op == TOK_MOD {
        out.append("(← ");
        out.append(if op == TOK_DIV { "Hiss.div " } else { "Hiss.emod " });
        write_inline_expr(db, st, lhs, out, true);
        out.append(" ");
        write_inline_expr(db, st, rhs, out, true);
        out.append(")");
        return;
    }
    if op == TOK_SHL || op == TOK_SHR {
        if paren { out.append("("); }
        out.append(if op == TOK_SHL { "Hiss.shl " } else { "Hiss.shr " });
        write_inline_expr(db, st, lhs, out, true);
        out.append(" ");
        write_inline_expr(db, st, rhs, out, true);
        if paren { out.append(")"); }
        return;
    }
    if paren { out.append("("); }
    write_inline_expr(db, st, lhs, out, true);
    write_lean_bin_op(out, op);
    write_inline_expr(db, st, rhs, out, true);
    if paren { out.append(")"); }
}

fn write_call_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let is_assert = name == "assert" && db.nodes[node_id].kind == AstKind.CallExpr;
    let monadic = !is_assert && is_abort_callee_node(db, st, node_id);
    if monadic { out.append("(← "); } else if paren { out.append("("); }
    if is_assert { out.append("Hiss.assert"); } else { write_lean_ident(out, name); }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        out.append(" ");
        write_inline_expr(db, st, child, out, true);
        child = db.nodes[child].next;
    }
    if monadic || paren { out.append(")"); }
}

recursive fn write_inline_raw(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let k = db.nodes[node_id].kind;
    if k == AstKind.BinaryExpr { write_bin_inline(db, st, node_id, out, paren); return; }
    if k == AstKind.UnaryExpr {
        let op = db.nodes[node_id].op_tok;
        let sub = db.nodes[node_id].first;
        let sub_k = if sub >= 0 { db.nodes[sub].kind } else { AstKind.Ident };
        if op == TOK_MINUS && st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) && sub_k != AstKind.IntLit {
            out.append("(← Hiss.negChecked ");
            write_inline_expr(db, st, sub, out, true);
            out.append(")");
            return;
        }
        if paren { out.append("("); }
        out.append(if op == TOK_MINUS { "-" } else if op == TOK_BANG { "!" } else { "~~~" });
        write_inline_expr(db, st, sub, out, true);
        if paren { out.append(")"); }
        return;
    }
    if k == AstKind.CastExpr { write_cast_inline(db, st, node_id, out); return; }
    if k == AstKind.FieldExpr { write_field_inline(db, st, node_id, out, paren); return; }
    if k == AstKind.IndexExpr {
        let base = db.nodes[node_id].first;
        let idx = if base >= 0 { db.nodes[base].next } else { -1 };
        out.append("(← Hiss.get ");
        write_inline_expr(db, st, base, out, true);
        out.append(" ");
        write_inline_expr(db, st, idx, out, true);
        out.append(")");
        return;
    }
    if k == AstKind.StructLit { write_struct_lit_inline(db, st, node_id, out); return; }
    if k == AstKind.IfExpr {
        let cond_n = db.nodes[node_id].first;
        let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
        out.append("(if ");
        write_inline_expr(db, st, cond_n, out, false);
        out.append(" then ");
        write_inline_expr(db, st, then_n, out, false);
        out.append(" else ");
        write_inline_expr(db, st, else_n, out, false);
        out.append(")");
        return;
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        write_call_inline(db, st, node_id, out, paren);
        return;
    }
    write_expr_atom(db, node_id, out);
}

recursive fn write_inline_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { out.append("0"); return; }
    let cty = db.nodes[node_id].coerce_ty;
    if cty != TyKind.Unknown && is_int_ty(cty) {
        out.append("(Hiss.cast ");
        write_inline_raw(db, st, node_id, out, true);
        out.append(" : ");
        out.append(lean_ty_kind_name(cty));
        out.append(")");
        return;
    }
    write_inline_raw(db, st, node_id, out, paren);
}

fn bapp<B>(ec: EmitCtx&, dst: B&, src: const u8[:]) {
    if src.len > dst.cap - dst.len {
        ec.buf_overflow = true;
    }
    for b in src {
        if dst.len < dst.cap {
            dst.push(b);
        }
    }
}

fn write_tmp_name(ec: EmitCtx&, dst: u8[..64]&) {
    dst.clear();
    dst.push('_');
    dst.push('h');
    var n = ec.tmp_counter;
    ec.tmp_counter = inc_i32(ec.tmp_counter);
    if n == 0 {
        dst.push('0');
        return;
    }
    var rev: u8[..16] = [];
    for step in 12 {
        guard n > 0 else { break; }
        let d = (n % 10) as u8;
        rev.push('0' + d);
        n = n / 10;
    }
    for step in rev.len {
        let idx = sub_i64(dec_i64(rev.len), step);
        if dst.len < dst.cap {
            dst.push(rev[idx]);
        } else {
            ec.buf_overflow = true;
        }
    }
}

fn bapp_lean_ident<B>(ec: EmitCtx&, dst: B&, name: const u8[:]) {
    let t = trim_ascii_ws(name);
    if is_lean_keyword(t) {
        bapp(ec, dst, "«");
        bapp(ec, dst, t);
        bapp(ec, dst, "»");
        return;
    }
    bapp(ec, dst, t);
}

fn finish_lowered(
    out:    u8[>..]&,
    ec:     EmitCtx&,
    depth:  i32,
    action: const u8[:],
    val:    u8[..2048]&,
) {
    var tmp: u8[..64] = [];
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" ← ");
    out.append(action);
    out.append("\n");
    val.clear();
    bapp(ec, val, tmp[..]);
}

recursive fn lower_short_circuit(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..2048]&,
) {
    let op = db.nodes[node_id].op_tok;
    let lhs = db.nodes[node_id].first;
    let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    var lv: u8[..2048] = [];
    lower_expr_buf(db, st, ec, lhs, depth, out, lv);
    var tmp: u8[..64] = [];
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" ← if ");
    out.append(lv[..]);
    if op == TOK_ANDAND {
        out.append(" then do\n");
        var rv: u8[..2048] = [];
        lower_expr_buf(db, st, ec, rhs, add_i32(depth, 1), out, rv);
        write_indent(out, add_i32(depth, 1));
        out.append("pure ");
        out.append(rv[..]);
        out.append("\n");
        write_indent(out, depth);
        out.append("else pure false\n");
    } else {
        out.append(" then pure true else do\n");
        var rv: u8[..2048] = [];
        lower_expr_buf(db, st, ec, rhs, add_i32(depth, 1), out, rv);
        write_indent(out, add_i32(depth, 1));
        out.append("pure ");
        out.append(rv[..]);
        out.append("\n");
    }
    val.clear();
    bapp(ec, val, tmp[..]);
}

recursive fn lower_if_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..2048]&,
) {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    var cv: u8[..2048] = [];
    lower_expr_buf(db, st, ec, cond_n, depth, out, cv);
    var tmp: u8[..64] = [];
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" ← if ");
    out.append(cv[..]);
    out.append(" then do\n");
    var tv: u8[..2048] = [];
    lower_expr_buf(db, st, ec, then_n, add_i32(depth, 1), out, tv);
    write_indent(out, add_i32(depth, 1));
    out.append("pure ");
    out.append(tv[..]);
    out.append("\n");
    write_indent(out, depth);
    out.append("else do\n");
    var ev: u8[..2048] = [];
    lower_expr_buf(db, st, ec, else_n, add_i32(depth, 1), out, ev);
    write_indent(out, add_i32(depth, 1));
    out.append("pure ");
    out.append(ev[..]);
    out.append("\n");
    val.clear();
    bapp(ec, val, tmp[..]);
}

recursive fn lower_bin_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..2048]&,
) {
    let op = db.nodes[node_id].op_tok;
    if op == TOK_ANDAND || op == TOK_OROR {
        lower_short_circuit(db, st, ec, node_id, depth, out, val);
        return;
    }
    let lhs = db.nodes[node_id].first;
    let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    var lv: u8[..2048] = [];
    var rv: u8[..2048] = [];
    lower_expr_buf(db, st, ec, lhs, depth, out, lv);
    lower_expr_buf(db, st, ec, rhs, depth, out, rv);
    let dbg_fn = if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        debug_bin_helper(op)
    } else {
        ""
    };
    var act: u8[..2048] = [];
    if dbg_fn.len > 0 || op == TOK_DIV || op == TOK_MOD {
        if dbg_fn.len > 0 { bapp(ec, act, dbg_fn); }
        else { bapp(ec, act, if op == TOK_DIV { "Hiss.div" } else { "Hiss.emod" }); }
        bapp(ec, act, " (");
        bapp(ec, act, lv[..]);
        bapp(ec, act, ") (");
        bapp(ec, act, rv[..]);
        bapp(ec, act, ")");
        finish_lowered(out, ec, depth, act[..], val);
        return;
    }
    val.clear();
    if op == TOK_SHL || op == TOK_SHR {
        bapp(ec, val, if op == TOK_SHL { "(Hiss.shl (" } else { "(Hiss.shr (" });
        bapp(ec, val, lv[..]);
        bapp(ec, val, ") (");
        bapp(ec, val, rv[..]);
        bapp(ec, val, "))");
        return;
    }
    bapp(ec, val, "((");
    bapp(ec, val, lv[..]);
    bapp(ec, val, ")");
    var opb: u8[..16] = [];
    {
        var tmp_op: u8[>..] = [];
        write_lean_bin_op(tmp_op, op);
        bapp(ec, opb, tmp_op[..]);
    }
    bapp(ec, val, opb[..]);
    bapp(ec, val, "(");
    bapp(ec, val, rv[..]);
    bapp(ec, val, "))");
}

recursive fn lower_call_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..2048]&,
) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    var call_buf: u8[..2048] = [];
    bapp_lean_ident(ec, call_buf, name);
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        var av: u8[..2048] = [];
        lower_expr_buf(db, st, ec, child, depth, out, av);
        bapp(ec, call_buf, " (");
        bapp(ec, call_buf, av[..]);
        bapp(ec, call_buf, ")");
        child = db.nodes[child].next;
    }
    let pidx = find_plan_by_node(db, st, node_id);
    let monadic = pidx >= 0 && pidx < st.plans.len && st.plans[pidx].may_abort;
    if monadic {
        finish_lowered(out, ec, depth, call_buf[..], val);
        return;
    }
    val.clear();
    bapp(ec, val, "(");
    bapp(ec, val, call_buf[..]);
    bapp(ec, val, ")");
}

recursive fn lower_expr_buf(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..2048]&,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { val.clear(); bapp(ec, val, "0"); return; }
    if !node_may_abort(db, st, node_id) {
        var tmp: u8[>..] = [];
        write_inline_expr(db, st, node_id, tmp, false);
        val.clear();
        bapp(ec, val, tmp[..]);
        return;
    }
    let k = db.nodes[node_id].kind;
    var raw: u8[..2048] = [];
    if k == AstKind.BinaryExpr {
        lower_bin_expr(db, st, ec, node_id, depth, out, raw);
    } else if k == AstKind.IfExpr {
        lower_if_expr(db, st, ec, node_id, depth, out, raw);
    } else if k == AstKind.IndexExpr {
        let base = db.nodes[node_id].first;
        let idx = if base >= 0 { db.nodes[base].next } else { -1 };
        var bv: u8[..2048] = [];
        var iv: u8[..2048] = [];
        lower_expr_buf(db, st, ec, base, depth, out, bv);
        lower_expr_buf(db, st, ec, idx, depth, out, iv);
        var act: u8[..2048] = [];
        bapp(ec, act, "Hiss.get (");
        bapp(ec, act, bv[..]);
        bapp(ec, act, ") (");
        bapp(ec, act, iv[..]);
        bapp(ec, act, ")");
        finish_lowered(out, ec, depth, act[..], raw);
    } else if k == AstKind.UnaryExpr {
        let op = db.nodes[node_id].op_tok;
        var sv: u8[..2048] = [];
        lower_expr_buf(db, st, ec, db.nodes[node_id].first, depth, out, sv);
        if op == TOK_MINUS && st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
            var act: u8[..2048] = [];
            bapp(ec, act, "Hiss.negChecked (");
            bapp(ec, act, sv[..]);
            bapp(ec, act, ")");
            finish_lowered(out, ec, depth, act[..], raw);
        } else {
            bapp(ec, raw, if op == TOK_MINUS { "(-(" } else if op == TOK_BANG { "(!(" } else { "(~~~(" });
            bapp(ec, raw, sv[..]);
            bapp(ec, raw, "))");
        }
    } else if k == AstKind.CastExpr {
        let lhs = db.nodes[node_id].first;
        let tname = lean_scalar_type(text_of(db, db.nodes[node_id].aux_span));
        var lv: u8[..2048] = [];
        lower_expr_buf(db, st, ec, lhs, depth, out, lv);
        if st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs {
            var act: u8[..2048] = [];
            bapp(ec, act, "(Hiss.castChecked (");
            bapp(ec, act, lv[..]);
            bapp(ec, act, ") : Res ");
            bapp(ec, act, tname);
            bapp(ec, act, ")");
            finish_lowered(out, ec, depth, act[..], raw);
        } else {
            bapp(ec, raw, "(Hiss.cast (");
            bapp(ec, raw, lv[..]);
            bapp(ec, raw, ") : ");
            bapp(ec, raw, tname);
            bapp(ec, raw, ")");
        }
    } else if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        lower_call_expr(db, st, ec, node_id, depth, out, raw);
    } else {
        var tmp: u8[>..] = [];
        write_inline_raw(db, st, node_id, tmp, false);
        bapp(ec, raw, tmp[..]);
    }
    val.clear();
    let cty = db.nodes[node_id].coerce_ty;
    if cty != TyKind.Unknown && is_int_ty(cty) {
        bapp(ec, val, "(Hiss.cast ");
        bapp(ec, val, raw[..]);
        bapp(ec, val, " : ");
        bapp(ec, val, lean_ty_kind_name(cty));
        bapp(ec, val, ")");
        return;
    }
    bapp(ec, val, raw[..]);
}

fn lower_expr_to_val(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[>..]&,
) {
    var buf: u8[..2048] = [];
    lower_expr_buf(db, st, ec, node_id, depth, out, buf);
    val.clear();
    val.append(buf[..]);
}
