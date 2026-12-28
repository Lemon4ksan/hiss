// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Flat index-tree CST/AST token-range parser for Goose modules.

import std;
import model.db;
import config.loader;

fn tok_at(db: const CompilerDb&, idx: i32) -> Token {
    guard idx >= 0 && idx < db.tokens.len else { return Token { kind: TOK_EOF, .. }; }
    return db.tokens[idx];
}

fn tok_kind(db: const CompilerDb&, idx: i32) -> u8 {
    return tok_at(db, idx).kind;
}

fn span_of_range(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> Span {
    guard start_tok >= 0 && end_tok > start_tok && start_tok < db.tokens.len else {
        return Span { .. };
    }
    let last_idx = min(dec_i32(end_tok) as i64, dec_i64(db.tokens.len)) as i32;
    let t0 = tok_at(db, start_tok).span;
    let t1 = tok_at(db, last_idx).span;
    let end_at = add_i32(t1.at, t1.len);
    return Span {
        file_id: t0.file_id,
        at:      t0.at,
        len:     max(0, sub_i32(end_at, t0.at)),
        line:    t0.line,
        col:     t0.col,
    };
}

fn unquote_span(s: Span) -> Span {
    guard s.len >= 2 else { return s; }
    return Span {
        file_id: s.file_id,
        at:      inc_i32(s.at),
        len:     sub_i32(s.len, 2),
        line:    s.line,
        col:     inc_i32(s.col),
    };
}

fn is_open_delim(k: u8) -> bool {
    return k == TOK_LPAREN || k == TOK_LBRACKET || k == TOK_LCURLY;
}

fn is_close_delim(k: u8) -> bool {
    return k == TOK_RPAREN || k == TOK_RBRACKET || k == TOK_RCURLY;
}

fn step_delim_depth(k: u8, depth: i32) -> i32 {
    if is_open_delim(k) { return inc_i32(depth); }
    if is_close_delim(k) { return max(0, dec_i32(depth)); }
    return depth;
}

fn find_matching_delim(db: const CompilerDb&, open_tok: i32, limit_tok: i32) -> i32 {
    let count = sub_i32(limit_tok, open_tok);
    guard count > 0 else { return open_tok; }
    var depth: i32 = 0;
    for step in count {
        let idx = add_i32(open_tok, step);
        let k = tok_kind(db, idx);
        depth = step_delim_depth(k, depth);
        if depth == 0 {
            return idx;
        }
    }
    return dec_i32(limit_tok);
}

fn find_matching_open_backward(db: const CompilerDb&, start_tok: i32, close_tok: i32) -> i32 {
    let count = inc_i32(sub_i32(close_tok, start_tok));
    guard count > 0 else { return start_tok; }
    var depth: i32 = 0;
    for step in count {
        let idx = sub_i32(close_tok, step);
        let k = tok_kind(db, idx);
        if is_close_delim(k) {
            depth = inc_i32(depth);
        } else if is_open_delim(k) {
            depth = dec_i32(depth);
            if depth == 0 {
                return idx;
            }
        }
    }
    return -1;
}

fn find_top_level_tok(db: const CompilerDb&, start_tok: i32, limit_tok: i32, target: u8) -> i32 {
    let count = sub_i32(limit_tok, start_tok);
    guard count > 0 else { return -1; }
    var depth: i32 = 0;
    for step in count {
        let idx = add_i32(start_tok, step);
        let k = tok_kind(db, idx);
        if depth == 0 && k == target {
            return idx;
        }
        depth = step_delim_depth(k, depth);
    }
    return -1;
}

fn find_stmt_semi_or_sync(db: const CompilerDb&, start_tok: i32, limit_tok: i32) -> i32 {
    let count = sub_i32(limit_tok, start_tok);
    guard count > 0 else { return start_tok; }
    var depth: i32 = 0;
    for step in count {
        let idx = add_i32(start_tok, step);
        let k = tok_kind(db, idx);
        if depth == 0 && (k == TOK_SEMI || k == TOK_RCURLY) {
            return idx;
        }
        depth = step_delim_depth(k, depth);
    }
    return limit_tok;
}

fn strip_outer_parens(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> i32, i32 {
    var s = start_tok;
    var e = end_tok;
    let bound = sub_i32(e, s);
    for step in bound {
        guard inc_i32(s) < e && tok_kind(db, s) == TOK_LPAREN else { break; }
        let close_idx = find_matching_delim(db, s, e);
        guard close_idx == dec_i32(e) else { break; }
        s = inc_i32(s);
        e = dec_i32(e);
    }
    return s, e;
}

// A name, or a word goose reads as a keyword only in context, which is a
// name everywhere else (`from`, `inline`, `yield`, ...). `type`, `simd`,
// `reusable` and `block` are keywords everywhere.
fn is_ident_like(k: u8) -> bool {
    if k == TOK_IDENT || k == TOK_FROM || k == TOK_INLINE || k == TOK_CHECKFREE { return true; }
    if k == TOK_ROOT || k == TOK_DEPRECATED || k == TOK_TRUSTED || k == TOK_CORO { return true; }
    return k == TOK_LINEAR || k == TOK_YIELD || k == TOK_RESUME;
}

// goose's keywords that hiss lexes as names: `pad` and the primitive types
// (goose's lexer.h, TOKENS_KEYWORDS).
fn is_goose_keyword_text(t: const u8[:]) -> bool {
    if t == "pad" || t == "bool" || t == "varint" { return true; }
    if t == "i8" || t == "i16" || t == "i32" || t == "i64" { return true; }
    if t == "u8" || t == "u16" || t == "u32" || t == "u64" { return true; }
    return t == "f32" || t == "f64";
}

// Whether goose lexes the token as a keyword, which is never a name.
fn is_goose_keyword_tok(db: const CompilerDb&, idx: i32) -> bool {
    let k = tok_kind(db, idx);
    if k == TOK_IDENT { return is_goose_keyword_text(text_of(db, tok_at(db, idx).span)); }
    let keyword = (k >= TOK_NAMESPACE && k <= TOK_EXPORT) || (k >= TOK_SIMD && k <= TOK_RESUME);
    return keyword && !is_ident_like(k);
}

// "<what> ..., found '<token>'", goose's words for a token it did not expect.
fn record_found_diag(db: CompilerDb&, idx: i32, what: const u8[:]) {
    var msg: u8[>..] = [];
    msg.append(what);
    msg.append(", found '");
    msg.append(trim_ascii_ws(text_of(db, tok_at(db, idx).span)));
    msg.append("'");
    record_diag(db, tok_at(db, idx).span, msg[..]);
}

// A keyword where goose expects a name (ExpectIdent): goose's error. Whether
// the token is no keyword.
fn expect_goose_name(db: CompilerDb&, idx: i32, context: const u8[:]) -> bool {
    guard is_goose_keyword_tok(db, idx) else { return true; }
    var what: u8[>..] = [];
    what.append("expected identifier in ");
    what.append(context);
    record_found_diag(db, idx, what[..]);
    return false;
}

// The names of a declaration, comma-separated in [start_tok, end_tok): each
// starts with a name.
fn expect_goose_names(db: CompilerDb&, start_tok: i32, end_tok: i32, context: const u8[:]) {
    var cur = start_tok;
    for step in sub_i32(end_tok, start_tok) {
        guard cur < end_tok else { break; }
        expect_goose_name(db, cur, context);
        let comma = find_top_level_tok(db, cur, end_tok, TOK_COMMA);
        cur = if comma >= 0 { inc_i32(comma) } else { end_tok };
    }
}

// A declaration's name as goose's ParseDeclName reads it: `name`,
// `ns::name` or `::name`, each part a name.
fn expect_goose_decl_name(db: CompilerDb&, start_tok: i32, limit_tok: i32, context: const u8[:]) {
    guard start_tok < limit_tok else { return; }
    if tok_kind(db, start_tok) == TOK_COLONCOLON {
        if inc_i32(start_tok) < limit_tok { expect_goose_name(db, inc_i32(start_tok), context); }
        return;
    }
    expect_goose_name(db, start_tok, context);
    if add_i32(start_tok, 2) < limit_tok && tok_kind(db, inc_i32(start_tok)) == TOK_COLONCOLON {
        expect_goose_name(db, add_i32(start_tok, 2), context);
    }
}

fn is_assign_tok(k: u8) -> bool {
    if k == TOK_ASSIGN || k == TOK_REBIND || k == TOK_PLUSEQ || k == TOK_MINUSEQ { return true; }
    if k == TOK_MULEQ || k == TOK_DIVEQ || k == TOK_MODEQ || k == TOK_OREQ { return true; }
    if k == TOK_INC || k == TOK_DEC { return true; }
    return k == TOK_ANDEQ || k == TOK_XOREQ || k == TOK_SHLEQ || k == TOK_SHREQ;
}

fn is_operand_end_tok(k: u8) -> bool {
    if is_ident_like(k) || k == TOK_NUMBER || k == TOK_FLOAT { return true; }
    if k == TOK_STRING || k == TOK_RAW_STRING || k == TOK_CHAR { return true; }
    if k == TOK_TRUE || k == TOK_FALSE || k == TOK_NULL || k == TOK_SELF { return true; }
    if k == TOK_RPAREN || k == TOK_RBRACKET || k == TOK_RCURLY { return true; }
    return k == TOK_GT || k == TOK_AMP || k == TOK_QUESTION;
}

fn bin_op_prec(k: u8) -> i32 {
    if k == TOK_OROR { return 1; }
    if k == TOK_ANDAND { return 2; }
    if k == TOK_EQ || k == TOK_NE || k == TOK_REF_EQ || k == TOK_REF_NE { return 3; }
    if k == TOK_LT || k == TOK_LE || k == TOK_GT || k == TOK_GE { return 4; }
    if k == TOK_PIPE { return 5; }
    if k == TOK_CARET { return 6; }
    if k == TOK_AMP { return 7; }
    if k == TOK_SHL || k == TOK_SHR { return 8; }
    if k == TOK_PLUS || k == TOK_MINUS { return 9; }
    if k == TOK_MUL || k == TOK_DIV || k == TOK_MOD { return 10; }
    return 0;
}

fn is_generic_arg_tok(k: u8) -> bool {
    if is_ident_like(k) || k == TOK_CONST || k == TOK_VAR || k == TOK_FN { return true; }
    if k == TOK_NUMBER || k == TOK_FLOAT || k == TOK_COLONCOLON || k == TOK_COMMA { return true; }
    if k == TOK_DOTDOT || k == TOK_GROW || k == TOK_GROWSHRINK || k == TOK_COLON { return true; }
    if k == TOK_QUESTION || k == TOK_DOT || k == TOK_LPAREN || k == TOK_RPAREN { return true; }
    if k == TOK_LBRACKET || k == TOK_RBRACKET || k == TOK_AMP || k == TOK_MINUS { return true; }
    return k == TOK_LT || k == TOK_GT || k == TOK_SHR || k == TOK_ARROW;
}

// Whether goose takes the `<...>` closing at `gt_idx` for type arguments:
// `(`, `{` or `.` and a name follow it (goose's TryParseTyArgs: `f<T>(x)`,
// `S<T> { ... }`, `E<T>.A`). Otherwise `<` is a comparison.
fn follows_type_args(db: const CompilerDb&, gt_idx: i32, end_tok: i32) -> bool {
    let after = inc_i32(gt_idx);
    guard after < end_tok else { return false; }
    let k = tok_kind(db, after);
    if k == TOK_LPAREN || k == TOK_LCURLY { return true; }
    return k == TOK_DOT && inc_i32(after) < end_tok && is_ident_like(tok_kind(db, inc_i32(after)));
}

fn find_generic_call_gt(db: const CompilerDb&, lt_idx: i32, end_tok: i32) -> i32 {
    var depth: i32 = 1;
    let rem = sub_i32(sub_i32(end_tok, lt_idx), 1);
    guard rem > 0 else { return -1; }
    for step in rem {
        let idx = add_i32(inc_i32(lt_idx), step);
        let k = tok_kind(db, idx);
        guard is_generic_arg_tok(k) else { return -1; }
        if k == TOK_LT {
            depth = inc_i32(depth);
        } else if k == TOK_GT || k == TOK_SHR {
            let closes: i32 = if k == TOK_SHR { 2 } else { 1 };
            guard depth >= closes else { return -1; }
            depth = sub_i32(depth, closes);
            if depth == 0 {
                return if follows_type_args(db, idx, end_tok) { idx } else { -1 };
            }
        }
    }
    return -1;
}

// The first comma at depth 0 in [start_tok, end_tok), past type arguments
// (`dictionary<u64, bool> {}`): where a list of expressions splits.
fn find_top_level_comma(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> i32 {
    var depth:      i32 = 0;
    var skip_until: i32 = -1;
    for step in sub_i32(end_tok, start_tok) {
        let idx = add_i32(start_tok, step);
        if idx <= skip_until { continue; }
        let k = tok_kind(db, idx);
        if depth == 0 && k == TOK_COMMA { return idx; }
        if depth == 0 && k == TOK_LT && idx > start_tok && is_ident_like(tok_kind(db, dec_i32(idx))) {
            skip_until = find_generic_call_gt(db, idx, end_tok);
        }
        depth = step_delim_depth(k, depth);
    }
    return -1;
}

fn find_lowest_bin_op(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> i32 {
    let count = sub_i32(end_tok, start_tok);
    guard count > 1 else { return -1; }
    var depth:      i32 = 0;
    var skip_until: i32 = -1;
    var best_idx:   i32 = -1;
    var best_prec:  i32 = 100;
    for step in count {
        let idx = add_i32(start_tok, step);
        if idx <= skip_until { continue; }
        let k = tok_kind(db, idx);
        let prev_k = if idx > start_tok { tok_kind(db, dec_i32(idx)) } else { 0 };
        if depth == 0 && k == TOK_LT && is_ident_like(prev_k) {
            let gt_idx = find_generic_call_gt(db, idx, end_tok);
            if gt_idx > idx {
                skip_until = gt_idx;
                continue;
            }
        }
        let prec = bin_op_prec(k);
        if depth == 0 && idx > start_tok && prec > 0 && is_operand_end_tok(prev_k) {
            if prec <= best_prec {
                best_prec = prec;
                best_idx = idx;
            }
        }
        depth = step_delim_depth(k, depth);
    }
    return best_idx;
}

fn find_top_cast_op(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> i32 {
    let count = sub_i32(end_tok, start_tok);
    guard count > 1 else { return -1; }
    var depth: i32 = 0;
    var best:  i32 = -1;
    for step in count {
        let idx = add_i32(start_tok, step);
        let k = tok_kind(db, idx);
        if depth == 0 && idx > start_tok && (k == TOK_AS || k == TOK_AS_BANG) {
            best = idx;
        }
        depth = step_delim_depth(k, depth);
    }
    return best;
}

fn find_last_top_dot(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> i32 {
    let count = sub_i32(end_tok, start_tok);
    guard count > 1 else { return -1; }
    var depth:    i32 = 0;
    var last_dot: i32 = -1;
    for step in count {
        let idx = add_i32(start_tok, step);
        let k = tok_kind(db, idx);
        if depth == 0 && idx > start_tok && inc_i32(idx) < end_tok && k == TOK_DOT {
            last_dot = idx;
        }
        depth = step_delim_depth(k, depth);
    }
    return last_dot;
}

fn find_generic_suffix_bounds(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> i32, i32 {
    guard end_tok > start_tok else { return end_tok, -1; }
    let last_k = tok_kind(db, dec_i32(end_tok));
    guard last_k == TOK_GT || last_k == TOK_SHR else { return end_tok, -1; }
    var angle: i32 = 0;
    var depth: i32 = 0;
    let count = sub_i32(end_tok, start_tok);
    for step in count {
        let idx = sub_i32(dec_i32(end_tok), step);
        let k = tok_kind(db, idx);
        if is_close_delim(k) {
            depth = inc_i32(depth);
        } else if is_open_delim(k) {
            if depth == 0 { return end_tok, -1; }
            depth = dec_i32(depth);
        } else if depth == 0 {
            if k == TOK_GT {
                angle = inc_i32(angle);
            } else if k == TOK_SHR {
                angle = add_i32(angle, 2);
            } else if k == TOK_LT {
                angle = dec_i32(angle);
                if angle <= 0 && idx > start_tok {
                    return idx, dec_i32(end_tok);
                }
            } else if !is_generic_arg_tok(k) {
                return end_tok, -1;
            }
        }
    }
    return end_tok, -1;
}

fn parse_generic_args_range(db: CompilerDb&, lt_idx: i32, gt_idx: i32) -> i32, i32 {
    guard gt_idx > lt_idx else { return 0, 0; }
    let inner_s = inc_i32(lt_idx);
    let inner_e = gt_idx;
    let inner_e_adj = if tok_kind(db, gt_idx) == TOK_SHR { gt_idx } else { inner_e };
    let gen_start = db.nodes.len as i32;
    var gen_count: i32 = 0;
    var depth:     i32 = 0;
    var angle:     i32 = 0;
    var seg_s = inner_s;
    let bound = sub_i32(inner_e_adj, inner_s);
    for step in bound {
        let idx = add_i32(inner_s, step);
        let k = tok_kind(db, idx);
        if depth == 0 && angle == 0 && k == TOK_COMMA {
            if idx > seg_s {
                let sp = span_of_range(db, seg_s, idx);
                let gid = new_node(db, AstKind.GenericArg, sp);
                if gen_count > 0 { db.nodes[dec_i32(gid)].next = gid; }
                gen_count = inc_i32(gen_count);
            }
            seg_s = inc_i32(idx);
        } else if depth == 0 && k == TOK_LT {
            angle = inc_i32(angle);
        } else if depth == 0 && k == TOK_GT && angle > 0 {
            angle = dec_i32(angle);
        } else if depth == 0 && k == TOK_SHR && angle > 0 {
            angle = max(0, sub_i32(angle, 2));
        } else {
            depth = step_delim_depth(k, depth);
        }
    }
    if inner_e_adj > seg_s {
        var sp = span_of_range(db, seg_s, inner_e_adj);
        if tok_kind(db, gt_idx) == TOK_SHR {
            sp.len = inc_i32(sp.len);
        }
        let gid = new_node(db, AstKind.GenericArg, sp);
        if gen_count > 0 { db.nodes[dec_i32(gid)].next = gid; }
        gen_count = inc_i32(gen_count);
    }
    return gen_start, gen_count;
}

fn strip_generic_suffix(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> i32 {
    let callee_end, _ = find_generic_suffix_bounds(db, start_tok, end_tok);
    return callee_end;
}

recursive fn parse_arg_list(db: CompilerDb&, parent_id: i32, start_tok: i32, end_tok: i32) {
    var seg_start = start_tok;
    for step in sub_i32(end_tok, start_tok) {
        guard seg_start < end_tok else { break; }
        let comma = find_top_level_comma(db, seg_start, end_tok);
        let seg_end = if comma >= 0 { comma } else { end_tok };
        if seg_end > seg_start {
            append_child(db, parent_id, parse_expr(db, seg_start, seg_end));
        }
        seg_start = if comma >= 0 { inc_i32(comma) } else { end_tok };
    }
}

recursive fn parse_call_or_ufcs(db: CompilerDb&, s: i32, lparen: i32, e: i32) -> i32 {
    let full_span = span_of_range(db, s, e);
    let args_start = inc_i32(lparen);
    let args_end = dec_i32(e);
    let callee_end, gt_idx = find_generic_suffix_bounds(db, s, lparen);
    let pre_dot = sub_i32(callee_end, 2);
    if pre_dot >= s && tok_kind(db, pre_dot) == TOK_DOT {
        expect_goose_name(db, dec_i32(callee_end), "field access");
    }
    if pre_dot >= s && tok_kind(db, pre_dot) == TOK_DOT && is_ident_like(tok_kind(db, dec_i32(callee_end))) {
        let m_span = tok_at(db, dec_i32(callee_end)).span;
        var gen_s: i32 = 0;
        var gen_c: i32 = 0;
        if gt_idx >= 0 { gen_s, gen_c = parse_generic_args_range(db, callee_end, gt_idx); }
        let id = new_node(db, AstKind.UfcsCallExpr, m_span);
        db.nodes[id].aux_span = full_span;
        db.nodes[id].gen_start = gen_s;
        db.nodes[id].gen_count = gen_c;
        let recv_id = parse_expr(db, s, pre_dot);
        append_child(db, id, recv_id);
        parse_arg_list(db, id, args_start, args_end);
        return id;
    }
    let callee_span = span_of_range(db, s, callee_end);
    var gen_s: i32 = 0;
    var gen_c: i32 = 0;
    if gt_idx >= 0 { gen_s, gen_c = parse_generic_args_range(db, callee_end, gt_idx); }
    let id = new_node(db, AstKind.CallExpr, callee_span);
    db.nodes[id].aux_span = full_span;
    db.nodes[id].gen_start = gen_s;
    db.nodes[id].gen_count = gen_c;
    parse_arg_list(db, id, args_start, args_end);
    return id;
}

fn parse_struct_lit_fields(db: CompilerDb&, lit_id: i32, start_tok: i32, end_tok: i32) {
    var cur = start_tok;
    let bound = sub_i32(end_tok, start_tok);
    for step in bound {
        guard cur < end_tok else { break; }
        let comma = find_top_level_comma(db, cur, end_tok);
        let seg_end = if comma >= 0 { comma } else { end_tok };
        if tok_kind(db, cur) == TOK_DOTDOT {
            db.nodes[lit_id].flags = db.nodes[lit_id].flags | STRUCT_LIT_HAS_REST;
            cur = if comma >= 0 { inc_i32(comma) } else { end_tok };
            continue;
        }
        let colon = find_top_level_tok(db, cur, seg_end, TOK_COLON);
        if colon == inc_i32(cur) && is_goose_keyword_tok(db, cur) {
            record_found_diag(db, cur, "expression expected");
        }
        if colon > cur && inc_i32(colon) < seg_end {
            let f_span = span_of_range(db, cur, colon);
            let v_span = span_of_range(db, inc_i32(colon), seg_end);
            let fid = new_node(db, AstKind.FieldDecl, f_span);
            db.nodes[fid].aux_span = v_span;
            let val_id = parse_expr(db, inc_i32(colon), seg_end);
            append_child(db, fid, val_id);
            append_child(db, lit_id, fid);
        } else if cur < seg_end {
            let v_span = span_of_range(db, cur, seg_end);
            let fid = new_node(db, AstKind.FieldDecl, Span { .. });
            db.nodes[fid].aux_span = v_span;
            let val_id = parse_expr(db, cur, seg_end);
            append_child(db, fid, val_id);
            append_child(db, lit_id, fid);
        }
        cur = if comma >= 0 { inc_i32(comma) } else { end_tok };
    }
}

recursive fn parse_bracket_postfix(db: CompilerDb&, s: i32, lbrack: i32, e: i32) -> i32 {
    let full_span = span_of_range(db, s, e);
    let inner_start = inc_i32(lbrack);
    let inner_end = dec_i32(e);
    let dots = find_top_level_tok(db, inner_start, inner_end, TOK_DOTDOT);
    let has_col = find_top_level_tok(db, inner_start, inner_end, TOK_COLON) >= 0;
    let kind = if dots >= 0 || has_col { AstKind.SliceExpr } else { AstKind.IndexExpr };
    let id = new_node(db, kind, full_span);
    db.nodes[id].aux_span = span_of_range(db, inner_start, inner_end);
    append_child(db, id, parse_expr(db, s, lbrack));
    if kind == AstKind.IndexExpr && inner_start < inner_end {
        append_child(db, id, parse_expr(db, inner_start, inner_end));
    } else if kind == AstKind.SliceExpr {
        if has_col {
            db.nodes[id].flags = SLICE_FLAG_COLON;
        } else {
            var sflags: u8 = 0;
            if dots > inner_start {
                sflags = sflags | SLICE_FLAG_HAS_LO;
                var lo_s = inner_start;
                if tok_kind(db, lo_s) == TOK_CARET && inc_i32(lo_s) < dots {
                    sflags = sflags | SLICE_FLAG_NEG_LO;
                    lo_s = inc_i32(lo_s);
                }
                append_child(db, id, parse_expr(db, lo_s, dots));
            }
            if inc_i32(dots) < inner_end {
                sflags = sflags | SLICE_FLAG_HAS_HI;
                var hi_s = inc_i32(dots);
                if tok_kind(db, hi_s) == TOK_CARET && inc_i32(hi_s) < inner_end {
                    sflags = sflags | SLICE_FLAG_NEG_HI;
                    hi_s = inc_i32(hi_s);
                }
                append_child(db, id, parse_expr(db, hi_s, inner_end));
            }
            db.nodes[id].flags = sflags;
        }
    }
    return id;
}

// A keyword that never starts an expression, where hiss took it for a name
// (`return type;`); goose's "expression expected" for it.
fn is_stray_keyword(db: const CompilerDb&, idx: i32) -> bool {
    let k = tok_kind(db, idx);
    if k == TOK_TYPE || k == TOK_SIMD || k == TOK_REUSABLE || k == TOK_BLOCK { return true; }
    return k == TOK_IDENT && text_of(db, tok_at(db, idx).span) == "pad";
}

fn parse_leaf_atom(db: CompilerDb&, s: i32, e: i32, full_span: Span) -> i32 {
    let k0 = tok_kind(db, s);
    if inc_i32(s) == e && is_stray_keyword(db, s) {
        record_found_diag(db, s, "expression expected");
    }
    if inc_i32(s) == e {
        if k0 == TOK_NUMBER { return new_node(db, AstKind.IntLit, full_span); }
        if k0 == TOK_FLOAT { return new_node(db, AstKind.FloatLit, full_span); }
        if k0 == TOK_CHAR { return new_node(db, AstKind.CharLit, full_span); }
        if k0 == TOK_STRING || k0 == TOK_RAW_STRING {
            return new_node(db, AstKind.StringLit, full_span);
        }
        if k0 == TOK_NULL { return new_node(db, AstKind.NullLit, full_span); }
        if k0 == TOK_SELF { return new_node(db, AstKind.SelfExpr, full_span); }
        if k0 == TOK_TRUE || k0 == TOK_FALSE {
            let id = new_node(db, AstKind.BoolLit, full_span);
            db.nodes[id].const_val = if k0 == TOK_TRUE { 1 } else { 0 };
            db.nodes[id].has_const = true;
            return id;
        }
    }
    return new_node(db, AstKind.Ident, full_span);
}

recursive fn parse_trailing_block_node(db: CompilerDb&, lcurly: i32, rcurly: i32) -> i32 {
    let arrow = find_top_level_tok(db, inc_i32(lcurly), rcurly, TOK_FATARROW);
    let has_params = arrow > inc_i32(lcurly) && inc_i32(arrow) < rcurly;
    let p_span = if has_params { span_of_range(db, inc_i32(lcurly), arrow) } else { Span { .. } };
    let body_s = if has_params { inc_i32(arrow) } else { inc_i32(lcurly) };
    let tb = new_node(db, AstKind.TrailingBlock, p_span);
    append_child(db, tb, parse_block_range(db, body_s, rcurly));
    return tb;
}

recursive fn parse_postfix_or_leaf(db: CompilerDb&, s: i32, e: i32) -> i32 {
    let full_span = span_of_range(db, s, e);
    let last_k = tok_kind(db, dec_i32(e));
    if last_k == TOK_RPAREN {
        let lparen = find_matching_open_backward(db, s, dec_i32(e));
        if lparen > s { return parse_call_or_ufcs(db, s, lparen, e); }
    }
    if last_k == TOK_RBRACKET {
        let lbrack = find_matching_open_backward(db, s, dec_i32(e));
        if lbrack > s { return parse_bracket_postfix(db, s, lbrack, e); }
    }
    if last_k == TOK_RCURLY {
        let lcurly = find_matching_open_backward(db, s, dec_i32(e));
        if lcurly > s {
            if tok_kind(db, dec_i32(lcurly)) == TOK_RPAREN {
                let lparen = find_matching_open_backward(db, s, dec_i32(lcurly));
                if lparen > s {
                    let call_id = parse_call_or_ufcs(db, s, lparen, lcurly);
                    append_child(db, call_id, parse_trailing_block_node(db, lcurly, dec_i32(e)));
                    return call_id;
                }
            }
            let id = new_node(db, AstKind.StructLit, span_of_range(db, s, lcurly));
            db.nodes[id].aux_span = full_span;
            parse_struct_lit_fields(db, id, inc_i32(lcurly), dec_i32(e));
            return id;
        }
    }
    let dot_idx = find_last_top_dot(db, s, e);
    if dot_idx > s {
        if add_i32(dot_idx, 2) == e { expect_goose_name(db, inc_i32(dot_idx), "field access"); }
        let id = new_node(db, AstKind.FieldExpr, full_span);
        db.nodes[id].aux_span = span_of_range(db, inc_i32(dot_idx), e);
        append_child(db, id, parse_expr(db, s, dot_idx));
        return id;
    }
    return parse_leaf_atom(db, s, e, full_span);
}

fn is_stmt_head_tok(k: u8) -> bool {
    if k == TOK_LET || k == TOK_VAR || k == TOK_CONST || k == TOK_GUARD { return true; }
    if k == TOK_DEFER || k == TOK_FOR || k == TOK_WHILE || k == TOK_LOOP { return true; }
    return k == TOK_REUSABLE || k == TOK_BREAK || k == TOK_CONTINUE;
}

recursive fn parse_if_expr_branch(db: CompilerDb&, s: i32, e: i32) -> i32 {
    if s < e && tok_kind(db, s) == TOK_RETURN {
        let semi = find_stmt_semi_or_sync(db, inc_i32(s), e);
        let after_semi = if tok_kind(db, semi) == TOK_SEMI { inc_i32(semi) } else { semi };
        if after_semi >= e {
            let id = new_node(db, AstKind.ReturnStmt, span_of_range(db, inc_i32(s), semi));
            parse_return_values(db, id, inc_i32(s), semi);
            return id;
        }
        return parse_block_range(db, s, e);
    }
    if s < e && (is_stmt_head_tok(tok_kind(db, s)) || find_top_level_tok(db, s, e, TOK_SEMI) >= 0) {
        return parse_block_range(db, s, e);
    }
    return parse_expr(db, s, e);
}

recursive fn parse_if_expr(db: CompilerDb&, s: i32, e: i32, full_span: Span) -> i32 {
    let lcurly = find_top_level_tok(db, inc_i32(s), e, TOK_LCURLY);
    guard lcurly > s else { return new_node(db, AstKind.Ident, full_span); }
    let rcurly = find_matching_delim(db, lcurly, e);
    let id = new_node(db, AstKind.IfExpr, full_span);
    db.nodes[id].aux_span = span_of_range(db, inc_i32(s), lcurly);
    append_child(db, id, parse_expr(db, inc_i32(s), lcurly));
    append_child(db, id, parse_if_expr_branch(db, inc_i32(lcurly), rcurly));
    let else_tok = inc_i32(rcurly);
    if else_tok < e && tok_kind(db, else_tok) == TOK_ELSE {
        let after_else = inc_i32(else_tok);
        if after_else < e && tok_kind(db, after_else) == TOK_LCURLY {
            let else_end = find_matching_delim(db, after_else, e);
            append_child(db, id, parse_if_expr_branch(db, inc_i32(after_else), else_end));
        } else if after_else < e {
            append_child(db, id, parse_expr(db, after_else, e));
        }
    }
    return id;
}

recursive fn if_expr_end_tok(db: const CompilerDb&, s: i32, e: i32) -> i32 {
    guard s < e && tok_kind(db, s) == TOK_IF else { return -1; }
    let lcurly = find_top_level_tok(db, inc_i32(s), e, TOK_LCURLY);
    guard lcurly > s else { return -1; }
    let rcurly = find_matching_delim(db, lcurly, e);
    guard rcurly > lcurly && rcurly < e else { return -1; }
    let else_tok = inc_i32(rcurly);
    if else_tok < e && tok_kind(db, else_tok) == TOK_ELSE {
        let after = inc_i32(else_tok);
        if after < e && tok_kind(db, after) == TOK_LCURLY {
            let er = find_matching_delim(db, after, e);
            return if er > after && er < e { inc_i32(er) } else { -1 };
        }
        if after < e && tok_kind(db, after) == TOK_IF {
            return if_expr_end_tok(db, after, e);
        }
    }
    return inc_i32(rcurly);
}

fn array_lit_has_expr_elems(db: const CompilerDb&, inner_s: i32, inner_e: i32) -> bool {
    guard sub_i32(inner_e, inner_s) > 0 else { return false; }
    return find_top_level_tok(db, inner_s, inner_e, TOK_SEMI) < 0;
}

recursive fn parse_expr(db: CompilerDb&, start_tok: i32, end_tok: i32) -> i32 {
    let s, e = strip_outer_parens(db, start_tok, end_tok);
    guard s < e else { return new_node(db, AstKind.Ident, Span { .. }); }
    let full_span = span_of_range(db, s, e);

    let k0 = tok_kind(db, s);
    if k0 == TOK_IDENT && sub_i32(e, s) >= 5 && trim_ascii_ws(text_of(db, tok_at(db, s).span)) == "default"
        && tok_kind(db, inc_i32(s)) == TOK_LT
        && (tok_kind(db, sub_i32(e, 3)) == TOK_GT || tok_kind(db, sub_i32(e, 3)) == TOK_SHR)
        && tok_kind(db, sub_i32(e, 2)) == TOK_LPAREN && tok_kind(db, dec_i32(e)) == TOK_RPAREN {
        let gt_idx = sub_i32(e, 3);
        let gen_s, gen_c = parse_generic_args_range(db, inc_i32(s), gt_idx);
        let id = new_node(db, AstKind.Ident, full_span);
        var aux_sp = span_of_range(db, add_i32(s, 2), gt_idx);
        if tok_kind(db, gt_idx) == TOK_SHR { aux_sp.len = inc_i32(aux_sp.len); }
        db.nodes[id].aux_span = aux_sp;
        db.nodes[id].gen_start = gen_s;
        db.nodes[id].gen_count = gen_c;
        return id;
    }
    if k0 == TOK_BLOCK && inc_i32(s) < e && tok_kind(db, inc_i32(s)) == TOK_LCURLY {
        let rc = find_matching_delim(db, inc_i32(s), e);
        if inc_i32(rc) == e {
            let id = new_node(db, AstKind.BlockExpr, full_span);
            append_child(db, id, parse_block_range(db, add_i32(s, 2), rc));
            return id;
        }
    }
    if k0 == TOK_LCURLY && find_matching_delim(db, s, e) == dec_i32(e) {
        let id = new_node(db, AstKind.BlockExpr, full_span);
        append_child(db, id, parse_block_range(db, inc_i32(s), dec_i32(e)));
        return id;
    }
    if k0 == TOK_IF && if_expr_end_tok(db, s, e) == e {
        return parse_if_expr(db, s, e, full_span);
    }
    if k0 == TOK_LBRACKET && find_matching_delim(db, s, e) == dec_i32(e) {
        let inner_s = inc_i32(s);
        let inner_e = dec_i32(e);
        let inner = if inner_s < inner_e { span_of_range(db, inner_s, inner_e) } else { Span { .. } };
        let id = new_node(db, AstKind.ArrayLit, inner);
        let semi = find_top_level_tok(db, inner_s, inner_e, TOK_SEMI);
        if semi > inner_s && inc_i32(semi) < inner_e {
            db.nodes[id].flags = ARRAY_LIT_FLAG_REPEAT;
            append_child(db, id, parse_expr(db, inner_s, semi));
            append_child(db, id, parse_expr(db, inc_i32(semi), inner_e));
        } else if array_lit_has_expr_elems(db, inner_s, inner_e) {
            var cur = inner_s;
            let bound = sub_i32(inner_e, inner_s);
            for step in bound {
                guard cur < inner_e else { break; }
                let comma = find_top_level_comma(db, cur, inner_e);
                let seg_e = if comma >= 0 { comma } else { inner_e };
                if cur < seg_e {
                    append_child(db, id, parse_expr(db, cur, seg_e));
                }
                cur = if comma >= 0 { inc_i32(comma) } else { inner_e };
            }
        }
        return id;
    }
    if k0 == TOK_MATCH {
        let ml = find_top_level_tok(db, inc_i32(s), e, TOK_LCURLY);
        if ml > s {
            let mr = find_matching_delim(db, ml, e);
            if inc_i32(mr) == e {
                return parse_match_expr(db, s, e, full_span);
            }
        }
    }

    let bin_idx = find_lowest_bin_op(db, s, e);
    if bin_idx > s && inc_i32(bin_idx) < e {
        let id = new_node(db, AstKind.BinaryExpr, full_span);
        db.nodes[id].op_tok = tok_kind(db, bin_idx);
        db.nodes[id].aux_span = tok_at(db, bin_idx).span;
        let lhs = parse_expr(db, s, bin_idx);
        let rhs = parse_expr(db, inc_i32(bin_idx), e);
        append_child(db, id, lhs);
        append_child(db, id, rhs);
        return id;
    }

    if (k0 == TOK_BANG || k0 == TOK_MINUS || k0 == TOK_TILDE || k0 == TOK_AMP) && inc_i32(s) < e {
        let id = new_node(db, AstKind.UnaryExpr, full_span);
        db.nodes[id].op_tok = k0;
        let sub = parse_expr(db, inc_i32(s), e);
        append_child(db, id, sub);
        return id;
    }

    let cast_idx = find_top_cast_op(db, s, e);
    if cast_idx > s && inc_i32(cast_idx) < e {
        let ck = tok_kind(db, cast_idx);
        let id = new_node(db, AstKind.CastExpr, full_span);
        db.nodes[id].op_tok = ck;
        db.nodes[id].cast_mode = if ck == TOK_AS_BANG { CastMode.TruncateAsBang } else { CastMode.CheckedAs };
        db.nodes[id].aux_span = span_of_range(db, inc_i32(cast_idx), e);
        let lhs = parse_expr(db, s, cast_idx);
        append_child(db, id, lhs);
        return id;
    }
    return parse_postfix_or_leaf(db, s, e);
}

fn find_top_assign_op(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> i32 {
    let count = sub_i32(end_tok, start_tok);
    guard count > 0 else { return -1; }
    var depth: i32 = 0;
    for step in count {
        let idx = add_i32(start_tok, step);
        let k = tok_kind(db, idx);
        if depth == 0 && is_assign_tok(k) {
            return idx;
        }
        depth = step_delim_depth(k, depth);
    }
    return -1;
}

fn has_hazard_tokens(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> bool {
    let count = sub_i32(end_tok, start_tok);
    guard count > 0 else { return true; }
    for step in count {
        let idx = add_i32(start_tok, step);
        if tok_kind(db, idx) == TOK_OTHER {
            return true;
        }
    }
    return false;
}

fn parse_ident_chain(db: CompilerDb&, start_tok: i32, end_tok: i32) -> i32, i32 {
    var head:  i32 = -1;
    var tail:  i32 = -1;
    var count: i32 = 0;
    var cur = start_tok;
    let bound = sub_i32(end_tok, start_tok);
    for step in bound {
        guard cur < end_tok else { break; }
        let comma = find_top_level_tok(db, cur, end_tok, TOK_COMMA);
        let seg_e = if comma >= 0 { comma } else { end_tok };
        if cur < seg_e {
            let nid = new_node(db, AstKind.Ident, span_of_range(db, cur, seg_e));
            if head < 0 { head = nid; } else { db.nodes[tail].next = nid; }
            tail = nid;
            count = inc_i32(count);
        }
        cur = if comma >= 0 { inc_i32(comma) } else { end_tok };
    }
    return max(0, head), count;
}

fn skip_reusable_prefix(db: const CompilerDb&, cur: i32, limit_tok: i32) -> i32, bool {
    guard cur < limit_tok && tok_kind(db, cur) == TOK_REUSABLE else { return cur, false; }
    var p = inc_i32(cur);
    if p + 1 < limit_tok && tok_kind(db, p) == TOK_LBRACKET && tok_kind(db, inc_i32(p)) == TOK_RBRACKET {
        p = add_i32(p, 2);
    }
    return p, true;
}

fn parse_let_or_var_stmt(db: CompilerDb&, block_id: i32, raw_cur: i32, limit_tok: i32) -> i32 {
    let cur, is_reusable = skip_reusable_prefix(db, raw_cur, limit_tok);
    let kw_tok = tok_kind(db, cur);
    let semi_idx = find_stmt_semi_or_sync(db, cur, limit_tok);
    let assign_idx = find_top_assign_op(db, inc_i32(cur), semi_idx);
    let next_pos = if tok_kind(db, semi_idx) == TOK_SEMI { inc_i32(semi_idx) } else { semi_idx };
    if assign_idx < 0 {
        let colon_only = find_top_level_tok(db, inc_i32(cur), semi_idx, TOK_COLON);
        if kw_tok == TOK_VAR && colon_only > inc_i32(cur) && inc_i32(colon_only) < semi_idx {
            expect_goose_names(db, inc_i32(cur), colon_only, "variable declaration");
            let lhs_span = span_of_range(db, inc_i32(cur), colon_only);
            let ty_sp = span_of_range(db, inc_i32(colon_only), semi_idx);
            let id = new_node(db, AstKind.LetDecl, lhs_span);
            db.nodes[id].op_tok = kw_tok;
            db.nodes[id].aux_span = ty_sp;
            db.nodes[id].extra_flags = LET_FLAG_NO_INIT | (if is_reusable { LET_FLAG_REUSABLE } else { 0 });
            let vt, _ = classify_val_type(text_of(db, ty_sp));
            db.nodes[id].val_type = vt;
            append_child(db, block_id, id);
            return next_pos;
        }
        let haz = new_node(db, AstKind.UnresolvedHazard, span_of_range(db, raw_cur, semi_idx));
        db.nodes[haz].aux_span = put_text(db, "unrecognized statement syntax");
        append_child(db, block_id, haz);
        return next_pos;
    }
    let colon_idx = find_top_level_tok(db, inc_i32(cur), assign_idx, TOK_COLON);
    let name_end = if colon_idx > inc_i32(cur) { colon_idx } else { assign_idx };
    expect_goose_names(db, inc_i32(cur), name_end, "variable declaration");
    let lhs_span = span_of_range(db, inc_i32(cur), name_end);
    let id = new_node(db, AstKind.LetDecl, lhs_span);
    let assign_k = tok_kind(db, assign_idx);
    db.nodes[id].op_tok = if assign_k == TOK_REBIND { TOK_REBIND } else { kw_tok };
    var eflags: u8 = if is_reusable { LET_FLAG_REUSABLE } else { 0 };
    if find_top_level_tok(db, inc_i32(cur), name_end, TOK_COMMA) >= 0 {
        eflags = eflags | LET_FLAG_MULTI;
        let es, ec = parse_ident_chain(db, inc_i32(cur), name_end);
        db.nodes[id].extra_start = es;
        db.nodes[id].extra_count = ec;
    }
    db.nodes[id].extra_flags = eflags;
    if colon_idx > inc_i32(cur) {
        let ty_sp = span_of_range(db, inc_i32(colon_idx), assign_idx);
        db.nodes[id].aux_span = ty_sp;
        let vt, _ = classify_val_type(text_of(db, ty_sp));
        db.nodes[id].val_type = vt;
    } else {
        db.nodes[id].aux_span = Span { .. };
    }
    let rhs_node = parse_expr(db, inc_i32(assign_idx), semi_idx);
    append_child(db, id, rhs_node);
    append_child(db, block_id, id);
    return next_pos;
}

recursive fn parse_guard_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let semi_idx = find_stmt_semi_or_sync(db, inc_i32(cur), limit_tok);
    let else_idx = find_top_level_tok(db, inc_i32(cur), semi_idx, TOK_ELSE);
    if else_idx < 0 {
        let cond_span = span_of_range(db, inc_i32(cur), semi_idx);
        let id = new_node(db, AstKind.GuardStmt, cond_span);
        append_child(db, id, parse_expr(db, inc_i32(cur), semi_idx));
        append_child(db, block_id, id);
        return if tok_kind(db, semi_idx) == TOK_SEMI { inc_i32(semi_idx) } else { semi_idx };
    }
    let lcurly = inc_i32(else_idx);
    guard lcurly < limit_tok && tok_kind(db, lcurly) == TOK_LCURLY else {
        record_diag(db, tok_at(db, cur).span, "guard else requires block");
        let sync = find_stmt_semi_or_sync(db, cur, limit_tok);
        return if tok_kind(db, sync) == TOK_SEMI { inc_i32(sync) } else { sync };
    }
    let rcurly = find_matching_delim(db, lcurly, limit_tok);
    let cond_span = span_of_range(db, inc_i32(cur), else_idx);
    let else_span = span_of_range(db, inc_i32(lcurly), rcurly);
    let id = new_node(db, AstKind.GuardStmt, cond_span);
    db.nodes[id].aux_span = else_span;
    append_child(db, id, parse_expr(db, inc_i32(cur), else_idx));
    append_child(db, id, parse_block_range(db, inc_i32(lcurly), rcurly));
    append_child(db, block_id, id);
    return inc_i32(rcurly);
}

recursive fn parse_defer_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let body_start = inc_i32(cur);
    if body_start < limit_tok && tok_kind(db, body_start) == TOK_LCURLY {
        let rcurly = find_matching_delim(db, body_start, limit_tok);
        let id = new_node(db, AstKind.DeferStmt, span_of_range(db, body_start, inc_i32(rcurly)));
        let inner_blk = parse_block_range(db, inc_i32(body_start), rcurly);
        append_child(db, id, inner_blk);
        append_child(db, block_id, id);
        let next = inc_i32(rcurly);
        return if next < limit_tok && tok_kind(db, next) == TOK_SEMI { inc_i32(next) } else { next };
    }
    let semi_idx = find_stmt_semi_or_sync(db, body_start, limit_tok);
    let id = new_node(db, AstKind.DeferStmt, span_of_range(db, body_start, semi_idx));
    let inner_blk = parse_block_range(db, body_start, semi_idx);
    append_child(db, id, inner_blk);
    append_child(db, block_id, id);
    return if tok_kind(db, semi_idx) == TOK_SEMI { inc_i32(semi_idx) } else { semi_idx };
}

recursive fn parse_if_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let lcurly = find_top_level_tok(db, inc_i32(cur), limit_tok, TOK_LCURLY);
    guard lcurly > cur else { return limit_tok; }
    let rcurly = find_matching_delim(db, lcurly, limit_tok);
    let cond_span = span_of_range(db, inc_i32(cur), lcurly);
    let id = new_node(db, AstKind.IfStmt, cond_span);
    append_child(db, id, parse_expr(db, inc_i32(cur), lcurly));
    append_child(db, id, parse_block_range(db, inc_i32(lcurly), rcurly));
    var next_pos = inc_i32(rcurly);
    if next_pos < limit_tok && tok_kind(db, next_pos) == TOK_ELSE {
        let after_else = inc_i32(next_pos);
        if after_else < limit_tok && tok_kind(db, after_else) == TOK_IF {
            next_pos = parse_if_stmt(db, id, after_else, limit_tok);
        } else if after_else < limit_tok && tok_kind(db, after_else) == TOK_LCURLY {
            let else_end = find_matching_delim(db, after_else, limit_tok);
            append_child(db, id, parse_block_range(db, inc_i32(after_else), else_end));
            next_pos = inc_i32(else_end);
        }
    }
    append_child(db, block_id, id);
    return next_pos;
}

fn parse_match_pat_item(db: CompilerDb&, s: i32, e: i32) -> i32 {
    let sp = span_of_range(db, s, e);
    if inc_i32(s) == e && tok_kind(db, s) == TOK_IDENT && trim_ascii_ws(text_of(db, sp)) == "_" {
        return new_node(db, AstKind.PatWild, sp);
    }
    let dots = find_top_level_tok(db, s, e, TOK_DOTDOT);
    if dots > s && inc_i32(dots) < e {
        let rid = new_node(db, AstKind.PatRange, sp);
        var pflags: u8 = 0;
        var lo_s = s;
        if tok_kind(db, lo_s) == TOK_MINUS && inc_i32(lo_s) < dots {
            pflags = pflags | PAT_FLAG_NEG_LO;
            lo_s = inc_i32(lo_s);
        }
        var hi_s = inc_i32(dots);
        if tok_kind(db, hi_s) == TOK_MINUS && inc_i32(hi_s) < e {
            pflags = pflags | PAT_FLAG_NEG_HI;
            hi_s = inc_i32(hi_s);
        }
        db.nodes[rid].extra_flags = pflags;
        db.nodes[rid].aux_span = span_of_range(db, hi_s, e);
        append_child(db, rid, parse_expr(db, lo_s, dots));
        append_child(db, rid, parse_expr(db, hi_s, e));
        return rid;
    }
    let amp = find_top_level_tok(db, s, e, TOK_AMP);
    if amp > s && inc_i32(amp) < e {
        expect_goose_name(db, inc_i32(amp), "match binding");
        let vid = new_node(db, AstKind.PatVariant, span_of_range(db, s, amp));
        db.nodes[vid].extra_flags = PAT_FLAG_REF_BIND;
        db.nodes[vid].aux_span = span_of_range(db, inc_i32(amp), e);
        return vid;
    }
    // A variant and its binder (`Circle c`, `Shape.Circle c`): two names in a
    // row. `world::GATE` is a constant (goose_spec.md §8.1).
    let last = dec_i32(e);
    let binder = is_ident_like(tok_kind(db, last)) || is_goose_keyword_tok(db, last);
    if sub_i32(e, s) >= 2 && is_ident_like(tok_kind(db, s)) && binder && is_ident_like(tok_kind(db, dec_i32(last))) {
        expect_goose_name(db, last, "match binding");
        let vid = new_node(db, AstKind.PatVariant, span_of_range(db, s, last));
        db.nodes[vid].aux_span = tok_at(db, dec_i32(e)).span;
        return vid;
    }
    let vid = new_node(db, AstKind.PatVariant, sp);
    if tok_kind(db, s) == TOK_MINUS && inc_i32(s) < e {
        db.nodes[vid].extra_flags = PAT_FLAG_NEG_LO;
    }
    return vid;
}

fn parse_match_pat_chain(db: CompilerDb&, pat_s: i32, pat_e: i32) -> i32, i32 {
    if find_top_level_tok(db, pat_s, pat_e, TOK_COMMA) >= 0 {
        let oid = new_node(db, AstKind.PatOr, span_of_range(db, pat_s, pat_e));
        var cur = pat_s;
        let bound = sub_i32(pat_e, pat_s);
        for step in bound {
            guard cur < pat_e else { break; }
            let comma = find_top_level_tok(db, cur, pat_e, TOK_COMMA);
            let seg_e = if comma >= 0 { comma } else { pat_e };
            if cur < seg_e {
                append_child(db, oid, parse_match_pat_item(db, cur, seg_e));
            }
            cur = if comma >= 0 { inc_i32(comma) } else { pat_e };
        }
        return oid, 1;
    }
    return parse_match_pat_item(db, pat_s, pat_e), 1;
}

recursive fn parse_one_match_arm(db: CompilerDb&, match_id: i32, cur: i32, end_tok: i32) -> i32 {
    let arrow = find_top_level_tok(db, cur, end_tok, TOK_FATARROW);
    guard arrow >= cur && inc_i32(arrow) < end_tok else { return end_tok; }
    let pat_span = span_of_range(db, cur, arrow);
    let pat_id, pat_cnt = parse_match_pat_chain(db, cur, arrow);
    let body_start = inc_i32(arrow);
    if tok_kind(db, body_start) == TOK_LCURLY {
        let body_end = find_matching_delim(db, body_start, end_tok);
        let arm = new_node(db, AstKind.MatchArm, pat_span);
        db.nodes[arm].aux_span = span_of_range(db, inc_i32(body_start), body_end);
        db.nodes[arm].extra_start = pat_id;
        db.nodes[arm].extra_count = pat_cnt;
        append_child(db, arm, parse_block_range(db, inc_i32(body_start), body_end));
        append_child(db, match_id, arm);
        return inc_i32(body_end);
    }
    let comma = find_top_level_comma(db, body_start, end_tok);
    let body_end = if comma >= 0 { comma } else { end_tok };
    let arm = new_node(db, AstKind.MatchArm, pat_span);
    db.nodes[arm].aux_span = span_of_range(db, body_start, body_end);
    db.nodes[arm].extra_start = pat_id;
    db.nodes[arm].extra_count = pat_cnt;
    append_child(db, arm, parse_expr(db, body_start, body_end));
    append_child(db, match_id, arm);
    return if comma >= 0 { inc_i32(comma) } else { end_tok };
}

recursive fn parse_match_arms(db: CompilerDb&, match_id: i32, start_tok: i32, end_tok: i32) {
    var cur = start_tok;
    let bound = sub_i32(end_tok, start_tok);
    for step in bound {
        guard cur < end_tok else { break; }
        let k = tok_kind(db, cur);
        if k == TOK_COMMA || k == TOK_SEMI {
            cur = inc_i32(cur);
        } else {
            cur = max(inc_i32(cur), parse_one_match_arm(db, match_id, cur, end_tok));
        }
    }
}

recursive fn parse_match_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let lcurly = find_top_level_tok(db, inc_i32(cur), limit_tok, TOK_LCURLY);
    guard lcurly > cur else { return limit_tok; }
    let rcurly = find_matching_delim(db, lcurly, limit_tok);
    let id = new_node(db, AstKind.MatchStmt, span_of_range(db, inc_i32(cur), lcurly));
    append_child(db, id, parse_expr(db, inc_i32(cur), lcurly));
    parse_match_arms(db, id, inc_i32(lcurly), rcurly);
    append_child(db, block_id, id);
    return inc_i32(rcurly);
}

recursive fn parse_match_expr(db: CompilerDb&, s: i32, e: i32, full_span: Span) -> i32 {
    let lcurly = find_top_level_tok(db, inc_i32(s), e, TOK_LCURLY);
    guard lcurly > s else { return new_node(db, AstKind.Ident, full_span); }
    let rcurly = find_matching_delim(db, lcurly, e);
    let id = new_node(db, AstKind.MatchStmt, full_span);
    db.nodes[id].flags = MATCH_FLAG_EXPR;
    append_child(db, id, parse_expr(db, inc_i32(s), lcurly));
    parse_match_arms(db, id, inc_i32(lcurly), rcurly);
    return id;
}

fn parse_for_binders(db: CompilerDb&, for_id: i32, s: i32, e: i32) {
    guard s < e else { return; }
    var head:  i32 = -1;
    var tail:  i32 = -1;
    var count: i32 = 0;
    var fflags = db.nodes[for_id].flags;
    var cur = s;
    let bound = sub_i32(e, s);
    for step in bound {
        guard cur < e else { break; }
        let comma = find_top_level_tok(db, cur, e, TOK_COMMA);
        let seg_e = if comma >= 0 { comma } else { e };
        var bs = cur;
        var is_ref = false;
        if tok_kind(db, bs) == TOK_AMP && inc_i32(bs) < seg_e {
            is_ref = true;
            fflags = fflags | FOR_FLAG_REF;
            bs = inc_i32(bs);
        }
        let col = find_top_level_tok(db, bs, seg_e, TOK_COLON);
        let name_e = if col > bs { col } else { seg_e };
        if bs < name_e {
            expect_goose_name(db, bs, if count == 0 { "for binding" } else { "for index binding" });
            let bid = new_node(db, AstKind.ParamDecl, span_of_range(db, bs, name_e));
            if is_ref { db.nodes[bid].extra_flags = PARAM_FLAG_VAR; }
            if col > bs && inc_i32(col) < seg_e {
                db.nodes[bid].aux_span = span_of_range(db, inc_i32(col), seg_e);
                fflags = fflags | FOR_FLAG_TYPED;
            }
            if head < 0 { head = bid; } else { db.nodes[tail].next = bid; }
            tail = bid;
            count = inc_i32(count);
        }
        cur = if comma >= 0 { inc_i32(comma) } else { e };
    }
    if count >= 2 { fflags = fflags | FOR_FLAG_HAS_IDX; }
    db.nodes[for_id].flags = fflags;
    db.nodes[for_id].extra_start = max(0, head);
    db.nodes[for_id].extra_count = count;
}

recursive fn parse_for_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let lcurly = find_top_level_tok(db, inc_i32(cur), limit_tok, TOK_LCURLY);
    guard lcurly >= inc_i32(cur) else { return limit_tok; }
    let rcurly = find_matching_delim(db, lcurly, limit_tok);
    let in_idx = find_top_level_tok(db, inc_i32(cur), lcurly, TOK_IN);
    let var_end = if in_idx > inc_i32(cur) { in_idx } else { lcurly };
    let var_span = span_of_range(db, inc_i32(cur), var_end);
    let id = new_node(db, AstKind.ForStmt, var_span);
    parse_for_binders(db, id, inc_i32(cur), var_end);
    if in_idx > inc_i32(cur) && inc_i32(in_idx) < lcurly {
        let iter_start = inc_i32(in_idx);
        let dots = find_top_level_tok(db, iter_start, lcurly, TOK_DOTDOT);
        if dots > iter_start && inc_i32(dots) < lcurly {
            db.nodes[id].flags = db.nodes[id].flags | FOR_FLAG_RANGE | FOR_FLAG_TWO_ARG;
            append_child(db, id, parse_expr(db, iter_start, dots));
            append_child(db, id, parse_expr(db, inc_i32(dots), lcurly));
        } else {
            append_child(db, id, parse_expr(db, iter_start, lcurly));
        }
    }
    append_child(db, id, parse_block_range(db, inc_i32(lcurly), rcurly));
    append_child(db, block_id, id);
    return inc_i32(rcurly);
}

recursive fn parse_const_for_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let for_tok = inc_i32(cur);
    let lcurly = find_top_level_tok(db, inc_i32(for_tok), limit_tok, TOK_LCURLY);
    guard lcurly > for_tok else { return limit_tok; }
    let rcurly = find_matching_delim(db, lcurly, limit_tok);
    let id = new_node(db, AstKind.ForStmt, span_of_range(db, inc_i32(for_tok), lcurly));
    db.nodes[id].flags = FOR_FLAG_CONST;
    let in_idx = find_top_level_tok(db, inc_i32(for_tok), lcurly, TOK_IN);
    if in_idx > inc_i32(for_tok) && inc_i32(in_idx) < lcurly {
        db.nodes[id].aux_span = span_of_range(db, inc_i32(in_idx), lcurly);
        if tok_kind(db, inc_i32(for_tok)) == TOK_LT {
            let gs, gc = parse_generic_args_range(db, inc_i32(for_tok), dec_i32(in_idx));
            db.nodes[id].gen_start = gs;
            db.nodes[id].gen_count = gc;
        }
    }
    append_child(db, id, parse_block_range(db, inc_i32(lcurly), rcurly));
    append_child(db, block_id, id);
    return inc_i32(rcurly);
}

recursive fn parse_const_if_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let if_tok = inc_i32(cur);
    let lcurly = find_top_level_tok(db, inc_i32(if_tok), limit_tok, TOK_LCURLY);
    guard lcurly > if_tok else { return limit_tok; }
    let rcurly = find_matching_delim(db, lcurly, limit_tok);
    let id = new_node(db, AstKind.ConstIf, span_of_range(db, inc_i32(if_tok), lcurly));
    append_child(db, id, parse_expr(db, inc_i32(if_tok), lcurly));
    append_child(db, id, parse_block_range(db, inc_i32(lcurly), rcurly));
    var next_pos = inc_i32(rcurly);
    if next_pos < limit_tok && tok_kind(db, next_pos) == TOK_ELSE {
        let after = inc_i32(next_pos);
        if after + 1 < limit_tok && tok_kind(db, after) == TOK_CONST && tok_kind(db, inc_i32(after)) == TOK_IF {
            next_pos = parse_const_if_stmt(db, id, after, limit_tok);
        } else if after < limit_tok && tok_kind(db, after) == TOK_LCURLY {
            let ee = find_matching_delim(db, after, limit_tok);
            append_child(db, id, parse_block_range(db, inc_i32(after), ee));
            next_pos = inc_i32(ee);
        }
    }
    append_child(db, block_id, id);
    return next_pos;
}

fn parse_const_assert_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let semi = find_stmt_semi_or_sync(db, add_i32(cur, 2), limit_tok);
    let id = new_node(db, AstKind.ConstAssert, span_of_range(db, add_i32(cur, 2), semi));
    let comma = find_top_level_tok(db, add_i32(cur, 2), semi, TOK_COMMA);
    if comma > add_i32(cur, 2) && inc_i32(comma) < semi {
        append_child(db, id, parse_expr(db, add_i32(cur, 2), comma));
        db.nodes[id].aux_span = span_of_range(db, inc_i32(comma), semi);
    }
    append_child(db, block_id, id);
    return if tok_kind(db, semi) == TOK_SEMI { inc_i32(semi) } else { semi };
}

recursive fn parse_loop_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32, kind: AstKind) -> i32 {
    let lcurly = find_top_level_tok(db, inc_i32(cur), limit_tok, TOK_LCURLY);
    guard lcurly >= inc_i32(cur) else { return limit_tok; }
    let rcurly = find_matching_delim(db, lcurly, limit_tok);
    let id = new_node(db, kind, span_of_range(db, inc_i32(cur), lcurly));
    if kind == AstKind.WhileStmt && lcurly > inc_i32(cur) {
        append_child(db, id, parse_expr(db, inc_i32(cur), lcurly));
    }
    append_child(db, id, parse_block_range(db, inc_i32(lcurly), rcurly));
    append_child(db, block_id, id);
    return inc_i32(rcurly);
}

// The function a `return ... from` leaves, in [p, end): `f`, `::f` or
// `ns::f`.
fn is_return_target(db: const CompilerDb&, p: i32, end: i32) -> bool {
    let n = sub_i32(end, p);
    if n == 1 { return is_ident_like(tok_kind(db, p)); }
    if n == 2 { return tok_kind(db, p) == TOK_COLONCOLON && is_ident_like(tok_kind(db, inc_i32(p))); }
    guard n == 3 && tok_kind(db, inc_i32(p)) == TOK_COLONCOLON else { return false; }
    return is_ident_like(tok_kind(db, p)) && is_ident_like(tok_kind(db, add_i32(p, 2)));
}

// The `from` of `return ... from f` in [start_tok, end_tok), the values'
// end: `from` before the function's name ends the values, if any, as in
// goose (AtReturnFrom); elsewhere `from` is a name. -1 if there is none.
fn find_return_from(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> i32 {
    var depth: i32 = 0;
    for step in sub_i32(end_tok, start_tok) {
        let idx = add_i32(start_tok, step);
        let k = tok_kind(db, idx);
        let after_values = idx == start_tok || is_operand_end_tok(tok_kind(db, dec_i32(idx)));
        if depth == 0 && k == TOK_FROM && after_values && is_return_target(db, inc_i32(idx), end_tok) {
            return idx;
        }
        depth = step_delim_depth(k, depth);
    }
    return -1;
}

// A return's values and target, in [start_tok, end_tok).
fn parse_return_values(db: CompilerDb&, id: i32, start_tok: i32, end_tok: i32) {
    let from_idx = find_return_from(db, start_tok, end_tok);
    guard from_idx >= 0 else {
        if end_tok > start_tok { parse_arg_list(db, id, start_tok, end_tok); }
        return;
    }
    var rflags: u8 = RET_FLAG_FROM;
    if tok_kind(db, inc_i32(from_idx)) == TOK_COLONCOLON {
        rflags = rflags | RET_FLAG_FROM_GLOBAL;
    }
    db.nodes[id].flags = rflags;
    db.nodes[id].aux_span = span_of_range(db, inc_i32(from_idx), end_tok);
    if from_idx > start_tok { parse_arg_list(db, id, start_tok, from_idx); }
}

fn parse_return_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let semi_idx = find_stmt_semi_or_sync(db, inc_i32(cur), limit_tok);
    let id = new_node(db, AstKind.ReturnStmt, span_of_range(db, inc_i32(cur), semi_idx));
    parse_return_values(db, id, inc_i32(cur), semi_idx);
    append_child(db, block_id, id);
    return if tok_kind(db, semi_idx) == TOK_SEMI { inc_i32(semi_idx) } else { semi_idx };
}

fn parse_assign_targets_chain(db: CompilerDb&, start_tok: i32, end_tok: i32) -> i32, i32 {
    var head:  i32 = -1;
    var tail:  i32 = -1;
    var count: i32 = 0;
    var cur = start_tok;
    let bound = sub_i32(end_tok, start_tok);
    for step in bound {
        guard cur < end_tok else { break; }
        let comma = find_top_level_tok(db, cur, end_tok, TOK_COMMA);
        let seg_e = if comma >= 0 { comma } else { end_tok };
        if cur < seg_e {
            let tid = parse_expr(db, cur, seg_e);
            if head < 0 { head = tid; } else { db.nodes[tail].next = tid; }
            tail = tid;
            count = inc_i32(count);
        }
        cur = if comma >= 0 { inc_i32(comma) } else { end_tok };
    }
    return max(0, head), count;
}

recursive fn parse_assign_or_expr_stmt(
    db:        CompilerDb&,
    block_id:  i32,
    cur:       i32,
    limit_tok: i32,
    is_tail:   bool,
) -> i32 {
    let semi_idx = find_stmt_semi_or_sync(db, cur, limit_tok);
    let next_pos = if tok_kind(db, semi_idx) == TOK_SEMI { inc_i32(semi_idx) } else { semi_idx };
    if semi_idx > inc_i32(cur) && tok_kind(db, dec_i32(semi_idx)) == TOK_RCURLY {
        let lcurly = find_matching_open_backward(db, cur, dec_i32(semi_idx));
        if lcurly > cur && tok_kind(db, dec_i32(lcurly)) == TOK_RPAREN {
            let lparen = find_matching_open_backward(db, cur, dec_i32(lcurly));
            if lparen > cur {
                let call_id = parse_call_or_ufcs(db, cur, lparen, lcurly);
                append_child(db, call_id, parse_trailing_block_node(db, lcurly, dec_i32(semi_idx)));
                append_child(db, block_id, call_id);
                return next_pos;
            }
        }
    }
    if has_hazard_tokens(db, cur, semi_idx) {
        let haz = new_node(db, AstKind.UnresolvedHazard, span_of_range(db, cur, semi_idx));
        db.nodes[haz].aux_span = put_text(db, "unrecognized statement syntax");
        append_child(db, block_id, haz);
        return max(inc_i32(cur), next_pos);
    }
    let assign_idx = find_top_assign_op(db, cur, semi_idx);
    if assign_idx > cur && inc_i32(assign_idx) <= semi_idx {
        let id = new_node(db, AstKind.AssignStmt, span_of_range(db, cur, assign_idx));
        db.nodes[id].op_tok = tok_kind(db, assign_idx);
        if inc_i32(assign_idx) < semi_idx {
            db.nodes[id].aux_span = span_of_range(db, inc_i32(assign_idx), semi_idx);
            append_child(db, id, parse_expr(db, inc_i32(assign_idx), semi_idx));
        } else {
            db.nodes[id].aux_span = put_text(db, "1");
        }
        if find_top_level_tok(db, cur, assign_idx, TOK_COMMA) >= 0 {
            db.nodes[id].flags = db.nodes[id].flags | ASSIGN_FLAG_MULTI;
            let es, ec = parse_assign_targets_chain(db, cur, assign_idx);
            db.nodes[id].extra_start = es;
            db.nodes[id].extra_count = ec;
        } else if tok_kind(db, dec_i32(assign_idx)) == TOK_RBRACKET {
            let lbrack = find_matching_open_backward(db, cur, dec_i32(assign_idx));
            if lbrack > cur {
                db.nodes[id].flags = db.nodes[id].flags | ASSIGN_FLAG_INDEX;
                append_child(db, id, parse_expr(db, cur, lbrack));
                append_child(db, id, parse_expr(db, inc_i32(lbrack), dec_i32(assign_idx)));
            }
        } else if find_last_top_dot(db, cur, assign_idx) > cur {
            db.nodes[id].flags = db.nodes[id].flags | ASSIGN_FLAG_FIELD;
        }
        append_child(db, block_id, id);
        return next_pos;
    }
    let expr_id = parse_expr(db, cur, semi_idx);
    let ek = db.nodes[expr_id].kind;
    let at_block_end = is_tail && (semi_idx >= limit_tok || tok_kind(db, semi_idx) == TOK_RCURLY);
    if ek == AstKind.CallExpr || ek == AstKind.UfcsCallExpr || ek == AstKind.YieldExpr || at_block_end {
        append_child(db, block_id, expr_id);
        return next_pos;
    }
    let haz = new_node(db, AstKind.UnresolvedHazard, span_of_range(db, cur, semi_idx));
    db.nodes[haz].aux_span = put_text(db, "unrecognized statement syntax");
    append_child(db, block_id, haz);
    return max(inc_i32(cur), next_pos);
}

recursive fn parse_ctrl_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32, is_tail: bool) -> i32 {
    let k = tok_kind(db, cur);
    if k == TOK_IF { return parse_if_stmt(db, block_id, cur, limit_tok); }
    if k == TOK_MATCH { return parse_match_stmt(db, block_id, cur, limit_tok); }
    if k == TOK_CONST {
        let k1 = tok_kind(db, inc_i32(cur));
        if k1 == TOK_FOR { return parse_const_for_stmt(db, block_id, cur, limit_tok); }
        if k1 == TOK_IF { return parse_const_if_stmt(db, block_id, cur, limit_tok); }
        if k1 == TOK_IDENT && trim_ascii_ws(text_of(db, tok_at(db, inc_i32(cur)).span)) == "assert"
            && tok_kind(db, add_i32(cur, 2)) != TOK_ASSIGN && tok_kind(db, add_i32(cur, 2)) != TOK_COLON {
            return parse_const_assert_stmt(db, block_id, cur, limit_tok);
        }
        return parse_let_or_var_stmt(db, block_id, cur, limit_tok);
    }
    if k == TOK_FOR { return parse_for_stmt(db, block_id, cur, limit_tok); }
    if k == TOK_LOOP { return parse_loop_stmt(db, block_id, cur, limit_tok, AstKind.LoopStmt); }
    if k == TOK_WHILE { return parse_loop_stmt(db, block_id, cur, limit_tok, AstKind.WhileStmt); }
    if k == TOK_RETURN { return parse_return_stmt(db, block_id, cur, limit_tok); }
    if k == TOK_YIELD {
        let semi = find_stmt_semi_or_sync(db, inc_i32(cur), limit_tok);
        let yid = new_node(db, AstKind.YieldExpr, span_of_range(db, inc_i32(cur), semi));
        if semi > inc_i32(cur) { append_child(db, yid, parse_expr(db, inc_i32(cur), semi)); }
        append_child(db, block_id, yid);
        return if tok_kind(db, semi) == TOK_SEMI { inc_i32(semi) } else { semi };
    }
    if k == TOK_BREAK || k == TOK_CONTINUE {
        let sk = if k == TOK_BREAK { AstKind.BreakStmt } else { AstKind.ContinueStmt };
        let semi = find_stmt_semi_or_sync(db, inc_i32(cur), limit_tok);
        let sid = new_node(db, sk, span_of_range(db, cur, semi));
        if k == TOK_BREAK && semi > inc_i32(cur) {
            append_child(db, sid, parse_expr(db, inc_i32(cur), semi));
        }
        append_child(db, block_id, sid);
        return if tok_kind(db, semi) == TOK_SEMI { inc_i32(semi) } else { semi };
    }
    return parse_assign_or_expr_stmt(db, block_id, cur, limit_tok, is_tail);
}

recursive fn parse_one_stmt(db: CompilerDb&, block_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let k = tok_kind(db, cur);
    if k == TOK_SEMI { return inc_i32(cur); }
    if k == TOK_LET || k == TOK_VAR || k == TOK_REUSABLE {
        return parse_let_or_var_stmt(db, block_id, cur, limit_tok);
    }
    if k == TOK_GUARD { return parse_guard_stmt(db, block_id, cur, limit_tok); }
    if k == TOK_DEFER { return parse_defer_stmt(db, block_id, cur, limit_tok); }
    if at_fn_decl(db, cur) {
        var q = FnQuals { p: cur, limit: limit_tok, nested: true, .. };
        let fn_tok = scan_fn_quals(db, q);
        guard fn_tok >= 0 else { return skip_fn_decl(db, cur, limit_tok); }
        return parse_top_fn_ext(db, block_id, fn_tok, limit_tok, q.flags | FN_MOD_NESTED, q.dep_n, q.ext_n);
    }
    let misplaced = misplaced_fn_quals(db, cur, limit_tok);
    if misplaced >= 0 {
        // goose reads the first word as an expression statement.
        record_found_diag(db, inc_i32(cur), "';' expected after expression");
        let flags = qual_flags_in(db, cur, inc_i32(misplaced)) | FN_MOD_NESTED;
        return parse_top_fn_ext(db, block_id, misplaced, limit_tok, flags, -1, -1);
    }
    return parse_ctrl_stmt(db, block_id, cur, limit_tok, true);
}

recursive fn parse_block_range(db: CompilerDb&, start_tok: i32, end_tok: i32) -> i32 {
    let blk = new_node(db, AstKind.Block, span_of_range(db, start_tok, end_tok));
    var cur = start_tok;
    let bound = inc_i32(sub_i32(end_tok, start_tok));
    for step in bound {
        guard cur < end_tok else { break; }
        if tok_kind(db, cur) == TOK_RCURLY {
            cur = inc_i32(cur);
            continue;
        }
        let next_cur = parse_one_stmt(db, blk, cur, end_tok);
        cur = max(inc_i32(cur), next_cur);
    }
    return blk;
}

fn parse_top_import(db: CompilerDb&, mod_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let semi = find_stmt_semi_or_sync(db, inc_i32(cur), limit_tok);
    let from_idx = find_top_level_tok(db, inc_i32(cur), semi, TOK_FROM);
    let path_end = if from_idx > cur { from_idx } else { semi };
    for step in sub_i32(path_end, inc_i32(cur)) {
        expect_goose_name(db, add_i32(inc_i32(cur), step), "import");
    }
    if from_idx > cur && inc_i32(from_idx) < semi {
        let pkg_span = span_of_range(db, inc_i32(cur), from_idx);
        let dir_span = unquote_span(tok_at(db, inc_i32(from_idx)).span);
        let id = new_node(db, AstKind.Import, pkg_span);
        db.nodes[id].aux_span = dir_span;
        append_child(db, mod_id, id);
    } else {
        let imp_span = span_of_range(db, inc_i32(cur), semi);
        let id = new_node(db, AstKind.Import, imp_span);
        append_child(db, mod_id, id);
    }
    return inc_i32(semi);
}

fn parse_decl_name(db: const CompilerDb&, start_tok: i32, limit_tok: i32) -> Span, Span, bool, i32 {
    if start_tok < limit_tok && tok_kind(db, start_tok) == TOK_COLONCOLON {
        let nm_tok = inc_i32(start_tok);
        guard nm_tok < limit_tok else { return Span { .. }, Span { .. }, true, start_tok; }
        return tok_at(db, nm_tok).span, Span { .. }, true, inc_i32(nm_tok);
    }
    if add_i32(start_tok, 2) < limit_tok && tok_kind(db, inc_i32(start_tok)) == TOK_COLONCOLON {
        let ns_sp = tok_at(db, start_tok).span;
        let nm_sp = tok_at(db, add_i32(start_tok, 2)).span;
        return nm_sp, ns_sp, false, add_i32(start_tok, 3);
    }
    guard start_tok < limit_tok else { return Span { .. }, Span { .. }, false, start_tok; }
    return tok_at(db, start_tok).span, Span { .. }, false, inc_i32(start_tok);
}

fn parse_top_const_or_let(db: CompilerDb&, mod_id: i32, raw_cur: i32, limit_tok: i32) -> i32 {
    let cur, is_reusable = skip_reusable_prefix(db, raw_cur, limit_tok);
    let kw = tok_kind(db, cur);
    let semi = find_stmt_semi_or_sync(db, inc_i32(cur), limit_tok);
    let assign_idx = find_top_assign_op(db, inc_i32(cur), semi);
    let name_sp, ns_sp, is_glob, after_nm = parse_decl_name(db, inc_i32(cur), semi);
    expect_goose_decl_name(db, inc_i32(cur), semi, "global declaration");
    let kind = if kw == TOK_CONST { AstKind.ConstDecl } else { AstKind.LetDecl };
    let id = new_node(db, kind, name_sp);
    db.nodes[id].decl_ns_span = ns_sp;
    if is_glob { db.nodes[id].flags = IDENT_FLAG_GLOBAL_QUAL; }
    var eflags: u8 = if is_reusable { LET_FLAG_REUSABLE } else { 0 };
    if assign_idx >= after_nm {
        let assign_k = tok_kind(db, assign_idx);
        db.nodes[id].op_tok = if assign_k == TOK_REBIND { TOK_REBIND } else { kw };
        let colon_idx = find_top_level_tok(db, after_nm, assign_idx, TOK_COLON);
        if colon_idx >= after_nm && inc_i32(colon_idx) < assign_idx {
            db.nodes[id].aux_span = span_of_range(db, inc_i32(colon_idx), assign_idx);
        }
        let rhs_id = parse_expr(db, inc_i32(assign_idx), semi);
        append_child(db, id, rhs_id);
    } else {
        db.nodes[id].op_tok = kw;
        eflags = eflags | LET_FLAG_NO_INIT;
        let colon_idx = find_top_level_tok(db, after_nm, semi, TOK_COLON);
        if colon_idx >= after_nm && inc_i32(colon_idx) < semi {
            db.nodes[id].aux_span = span_of_range(db, inc_i32(colon_idx), semi);
        }
    }
    db.nodes[id].extra_flags = eflags;
    append_child(db, mod_id, id);
    return if tok_kind(db, semi) == TOK_SEMI { inc_i32(semi) } else { semi };
}

fn parse_top_enum(db: CompilerDb&, mod_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let name_sp, ns_sp, is_glob, after_nm = parse_decl_name(db, inc_i32(cur), limit_tok);
    expect_goose_decl_name(db, inc_i32(cur), limit_tok, "enum declaration");
    let after_gen, gen_s, gen_c = parse_generic_params_range(db, after_nm, limit_tok);
    let lcurly = find_top_level_tok(db, after_gen, limit_tok, TOK_LCURLY);
    guard lcurly > cur else { return limit_tok; }
    let rcurly = find_matching_delim(db, lcurly, limit_tok);
    let id = new_node(db, AstKind.EnumDecl, name_sp);
    db.nodes[id].decl_ns_span = ns_sp;
    db.nodes[id].gen_start = gen_s;
    db.nodes[id].gen_count = gen_c;
    if is_glob { db.nodes[id].flags = IDENT_FLAG_GLOBAL_QUAL; }
    var p = inc_i32(lcurly);
    let bound = sub_i32(rcurly, p);
    for step in bound {
        guard p < rcurly else { break; }
        let comma = find_top_level_tok(db, p, rcurly, TOK_COMMA);
        let seg_e = if comma >= 0 { comma } else { rcurly };
        if !is_ident_like(tok_kind(db, p)) {
            expect_goose_name(db, p, "enum variant");
        } else {
            let v_id = new_node(db, AstKind.FieldDecl, tok_at(db, p).span);
            let pl = find_top_level_tok(db, inc_i32(p), seg_e, TOK_LCURLY);
            if pl > p {
                let pr = find_matching_delim(db, pl, seg_e);
                parse_typed_member_list(db, v_id, AstKind.FieldDecl, inc_i32(pl), pr);
            }
            append_child(db, id, v_id);
        }
        p = if comma >= 0 { inc_i32(comma) } else { rcurly };
    }
    append_child(db, mod_id, id);
    return inc_i32(rcurly);
}

fn find_top_level_type_tok(db: const CompilerDb&, start_tok: i32, limit_tok: i32, target: u8) -> i32 {
    let count = sub_i32(limit_tok, start_tok);
    guard count > 0 else { return -1; }
    var depth: i32 = 0;
    var angle: i32 = 0;
    for step in count {
        let idx = add_i32(start_tok, step);
        let k = tok_kind(db, idx);
        if depth == 0 && angle == 0 && k == target {
            return idx;
        }
        if k == TOK_ASSIGN && depth == 0 {
            angle = 0;
        } else if k == TOK_LT && depth == 0 {
            angle = inc_i32(angle);
        } else if k == TOK_GT && depth == 0 && angle > 0 {
            angle = dec_i32(angle);
        } else if k == TOK_SHR && depth == 0 && angle > 0 {
            angle = max(0, sub_i32(angle, 2));
        }
        depth = step_delim_depth(k, depth);
    }
    return -1;
}

fn skip_generic_params_tok(db: const CompilerDb&, after_name_tok: i32, limit_tok: i32) -> i32 {
    guard after_name_tok < limit_tok && tok_kind(db, after_name_tok) == TOK_LT else {
        return after_name_tok;
    }
    let count = sub_i32(limit_tok, after_name_tok);
    var angle: i32 = 0;
    for step in count {
        let idx = add_i32(after_name_tok, step);
        let k = tok_kind(db, idx);
        if k == TOK_LT {
            angle = inc_i32(angle);
        } else if k == TOK_GT {
            angle = dec_i32(angle);
            if angle <= 0 {
                return inc_i32(idx);
            }
        } else if k == TOK_SHR {
            angle = sub_i32(angle, 2);
            if angle <= 0 {
                return inc_i32(idx);
            }
        } else if k == TOK_LCURLY && angle > 0 {
            return after_name_tok;
        }
    }
    return after_name_tok;
}

fn parse_generic_params_range(db: CompilerDb&, after_name_tok: i32, limit_tok: i32) -> i32, i32, i32 {
    let after_gen = skip_generic_params_tok(db, after_name_tok, limit_tok);
    guard after_gen > after_name_tok else { return after_name_tok, 0, 0; }
    let inner_s = inc_i32(after_name_tok);
    let inner_e = dec_i32(after_gen);
    let gen_start = db.nodes.len as i32;
    var gen_count: i32 = 0;
    var cur = inner_s;
    let bound = sub_i32(inner_e, inner_s);
    for step in bound {
        guard cur < inner_e else { break; }
        let comma = find_top_level_type_tok(db, cur, inner_e, TOK_COMMA);
        let seg_e = if comma >= 0 { comma } else { inner_e };
        if cur < seg_e {
            var pflags: u8 = 0;
            var nm_sp = tok_at(db, cur).span;
            var aux_sp = Span { .. };
            let col = find_top_level_type_tok(db, cur, seg_e, TOK_COLON);
            if col > cur && inc_i32(col) < seg_e {
                pflags = GEN_PARAM_FLAG_BOUND;
                aux_sp = span_of_range(db, inc_i32(col), seg_e);
            } else if add_i32(cur, 2) <= seg_e && tok_kind(db, cur) == TOK_IDENT
                && trim_ascii_ws(text_of(db, tok_at(db, cur).span)) == "i64" {
                pflags = GEN_PARAM_FLAG_CONST;
                aux_sp = tok_at(db, cur).span;
                nm_sp = tok_at(db, inc_i32(cur)).span;
            }
            expect_goose_name(db, if pflags == GEN_PARAM_FLAG_CONST { inc_i32(cur) } else { cur }, "generic parameter list");
            let gid = new_node(db, AstKind.GenericParam, nm_sp);
            db.nodes[gid].aux_span = aux_sp;
            db.nodes[gid].extra_flags = pflags;
            if gen_count > 0 { db.nodes[dec_i32(gid)].next = gid; }
            gen_count = inc_i32(gen_count);
        }
        cur = if comma >= 0 { inc_i32(comma) } else { inner_e };
    }
    return after_gen, gen_start, gen_count;
}

// What goose calls the list a member is in, for its errors.
fn member_list_context(db: const CompilerDb&, parent_id: i32) -> const u8[:] {
    let pk = db.nodes[parent_id].kind;
    if pk == AstKind.FnDecl { return "parameter list"; }
    if pk == AstKind.StructDecl { return "struct body"; }
    return "variant body";
}

fn parse_one_typed_member(db: CompilerDb&, parent_id: i32, kind: AstKind, raw_p: i32, end_tok: i32) -> i32 {
    let eq_first = find_top_level_tok(db, raw_p, end_tok, TOK_ASSIGN);
    let comma = if eq_first >= 0 {
        let c_before = find_top_level_type_tok(db, raw_p, eq_first, TOK_COMMA);
        if c_before >= 0 { c_before } else { find_top_level_comma(db, inc_i32(eq_first), end_tok) }
    } else {
        find_top_level_type_tok(db, raw_p, end_tok, TOK_COMMA)
    };
    let seg_end = if comma >= 0 { comma } else { end_tok };
    guard raw_p < seg_end else { return if comma >= 0 { inc_i32(comma) } else { end_tok }; }
    var p = raw_p;
    var pflags: u8 = 0;
    let pk = tok_kind(db, p);
    if kind == AstKind.ParamDecl && pk == TOK_VAR {
        pflags = pflags | PARAM_FLAG_VAR;
        p = inc_i32(p);
    } else if kind == AstKind.FieldDecl && pk == TOK_LET {
        pflags = pflags | PARAM_FLAG_LET_FIELD;
        p = inc_i32(p);
    } else if kind == AstKind.FieldDecl && pk == TOK_CONST {
        pflags = pflags | PARAM_FLAG_CONST_FIELD;
        p = inc_i32(p);
    } else if kind == AstKind.FieldDecl && pk == TOK_IDENT
        && trim_ascii_ws(text_of(db, tok_at(db, p).span)) == "pad"
        && find_top_level_tok(db, p, seg_end, TOK_COLON) < 0 {
        let mid = new_node(db, kind, tok_at(db, p).span);
        db.nodes[mid].extra_flags = PARAM_FLAG_PAD_FIELD;
        if inc_i32(p) < seg_end { db.nodes[mid].aux_span = span_of_range(db, inc_i32(p), seg_end); }
        append_child(db, parent_id, mid);
        return if comma >= 0 { inc_i32(comma) } else { end_tok };
    }
    expect_goose_name(db, p, member_list_context(db, parent_id));
    let colon = find_top_level_tok(db, p, seg_end, TOK_COLON);
    if colon > p && inc_i32(colon) < seg_end {
        let eq_idx = find_top_level_tok(db, inc_i32(colon), seg_end, TOK_ASSIGN);
        let ty_end = if eq_idx > colon { eq_idx } else { seg_end };
        let mid = new_node(db, kind, tok_at(db, p).span);
        db.nodes[mid].aux_span = span_of_range(db, inc_i32(colon), ty_end);
        if eq_idx > colon && inc_i32(eq_idx) < seg_end {
            pflags = pflags | PARAM_FLAG_HAS_DEFAULT;
            append_child(db, mid, parse_expr(db, inc_i32(eq_idx), seg_end));
        }
        db.nodes[mid].extra_flags = pflags;
        append_child(db, parent_id, mid);
    } else if kind == AstKind.ParamDecl && p < seg_end {
        let mid = new_node(db, kind, tok_at(db, p).span);
        db.nodes[mid].extra_flags = pflags | PARAM_FLAG_UNTYPED;
        append_child(db, parent_id, mid);
    }
    return if comma >= 0 { inc_i32(comma) } else { end_tok };
}

fn parse_typed_member_list(db: CompilerDb&, parent_id: i32, kind: AstKind, start_tok: i32, end_tok: i32) {
    var p = start_tok;
    let bound = sub_i32(end_tok, start_tok);
    for step in bound {
        guard p < end_tok else { break; }
        p = max(inc_i32(p), parse_one_typed_member(db, parent_id, kind, p, end_tok));
    }
}

fn parse_top_struct(db: CompilerDb&, mod_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let is_root = tok_kind(db, cur) == TOK_ROOT;
    let s_tok = if is_root { inc_i32(cur) } else { cur };
    let name_sp, ns_sp, is_glob, after_nm = parse_decl_name(db, inc_i32(s_tok), limit_tok);
    expect_goose_decl_name(db, inc_i32(s_tok), limit_tok, "struct declaration");
    let after_gen, gen_s, gen_c = parse_generic_params_range(db, after_nm, limit_tok);
    let lcurly = find_top_level_tok(db, after_gen, limit_tok, TOK_LCURLY);
    guard lcurly > s_tok else { return limit_tok; }
    let rcurly = find_matching_delim(db, lcurly, limit_tok);
    let id = new_node(db, AstKind.StructDecl, name_sp);
    db.nodes[id].decl_ns_span = ns_sp;
    db.nodes[id].gen_start = gen_s;
    db.nodes[id].gen_count = gen_c;
    if is_glob { db.nodes[id].flags = IDENT_FLAG_GLOBAL_QUAL; }
    if is_root { db.nodes[id].extra_flags = STRUCT_FLAG_ROOT; }
    parse_typed_member_list(db, id, AstKind.FieldDecl, inc_i32(lcurly), rcurly);
    append_child(db, mod_id, id);
    return inc_i32(rcurly);
}

fn parse_ret_type_list(db: CompilerDb&, s: i32, e: i32) -> i32, i32 {
    guard s < e else { return 0, 0; }
    let r_start = db.nodes.len as i32;
    var r_count: i32 = 0;
    var cur = s;
    let bound = sub_i32(e, s);
    for step in bound {
        guard cur < e else { break; }
        let comma = find_top_level_type_tok(db, cur, e, TOK_COMMA);
        let seg_e = if comma >= 0 { comma } else { e };
        if cur < seg_e {
            let rid = new_node(db, AstKind.TypeRef, span_of_range(db, cur, seg_e));
            if r_count > 0 { db.nodes[dec_i32(rid)].next = rid; }
            r_count = inc_i32(r_count);
        }
        cur = if comma >= 0 { inc_i32(comma) } else { e };
    }
    return r_start, r_count;
}

fn find_coro_clause_end(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> i32 {
    let count = sub_i32(end_tok, start_tok);
    guard count > 0 else { return end_tok; }
    for step in count {
        let idx = add_i32(start_tok, step);
        let k = tok_kind(db, idx);
        if k == TOK_YIELD || k == TOK_RESUME {
            return idx;
        }
    }
    return end_tok;
}

// The symbol after a function's signature (goose_spec.md §7.10): an
// extern's only, a string, and not one the deprecated `extern "sym" fn`
// gave already.
fn check_fn_symbol(db: CompilerDb&, mod_flags: u16, eq_sym: i32, hdr_end: i32, old_sym_n: i32, name_sp: Span) {
    guard eq_sym >= 0 else { return; }
    guard (mod_flags & FN_MOD_EXTERN) != 0 else {
        record_diag(db, tok_at(db, eq_sym).span, "only an extern fn takes a symbol after its signature: = \"symbol\" (§7.10)");
        return;
    }
    let sym = inc_i32(eq_sym);
    guard sym < hdr_end && tok_kind(db, sym) == TOK_STRING else {
        record_diag(db, tok_at(db, eq_sym).span, "an extern fn's symbol is a string: fn name(...) = \"symbol\"; (§7.10)");
        return;
    }
    guard old_sym_n >= 0 else { return; }
    let new_sym = text_of(db, unquote_span(tok_at(db, sym).span));
    var msg: u8[>..] = [];
    msg.append("extern fn ");
    msg.append(text_of(db, name_sp));
    msg.append(" names its symbol twice, as \"");
    msg.append(text_of(db, db.nodes[old_sym_n].span));
    msg.append("\" and \"");
    msg.append(new_sym);
    msg.append("\": write only = \"");
    msg.append(new_sym);
    msg.append("\"");
    record_diag(db, tok_at(db, sym).span, msg[..]);
}

recursive fn parse_top_fn_ext(
    db:        CompilerDb&,
    parent_id: i32,
    fn_kw_tok: i32,
    limit_tok: i32,
    mod_flags: u16,
    dep_msg_n: i32,
    ext_sym_n: i32,
) -> i32 {
    let name_sp, ns_sp, is_glob, after_nm = parse_decl_name(db, inc_i32(fn_kw_tok), limit_tok);
    expect_goose_decl_name(db, inc_i32(fn_kw_tok), limit_tok, "function declaration");
    let after_gen, gen_s, gen_c = parse_generic_params_range(db, after_nm, limit_tok);
    var all_mod = mod_flags;
    if gen_c > 0 { all_mod = all_mod | FN_MOD_GENERIC; }
    var legacy_flags: u8 = 0;
    if (all_mod & FN_MOD_RECURSIVE) != 0 { legacy_flags = legacy_flags | FN_FLAG_RECURSIVE; }
    if (all_mod & FN_MOD_GENERIC) != 0 { legacy_flags = legacy_flags | FN_FLAG_GENERIC; }
    if (all_mod & FN_MOD_EXTERN) != 0 { legacy_flags = legacy_flags | FN_FLAG_EXTERN; }

    let lparen = find_top_level_tok(db, after_gen, limit_tok, TOK_LPAREN);
    guard lparen >= after_gen else { return limit_tok; }
    let rparen = find_matching_delim(db, lparen, limit_tok);
    let semi_before = find_top_level_tok(db, inc_i32(rparen), limit_tok, TOK_SEMI);
    let body_lim = if semi_before >= 0 { semi_before } else { limit_tok };
    let lcurly = find_top_level_tok(db, inc_i32(rparen), body_lim, TOK_LCURLY);
    let has_body = lcurly > rparen;
    let hdr_end = if has_body { lcurly } else if semi_before >= 0 { semi_before } else { inc_i32(rparen) };
    let eq_sym = if !has_body { find_top_level_tok(db, inc_i32(rparen), hdr_end, TOK_ASSIGN) } else { -1 };
    let ret_lim = if eq_sym >= 0 { eq_sym } else { hdr_end };
    let arrow = find_top_level_tok(db, inc_i32(rparen), ret_lim, TOK_ARROW);
    let ret_end = if arrow >= 0 { find_coro_clause_end(db, inc_i32(arrow), ret_lim) } else { ret_lim };
    let ret_span = if arrow >= 0 && ret_end > inc_i32(arrow) {
        span_of_range(db, inc_i32(arrow), ret_end)
    } else {
        put_text(db, "void")
    };
    var ret_s: i32 = 0;
    var ret_c: i32 = 0;
    if arrow >= 0 && ret_end > inc_i32(arrow) {
        ret_s, ret_c = parse_ret_type_list(db, inc_i32(arrow), ret_end);
    }
    check_fn_symbol(db, all_mod, eq_sym, hdr_end, ext_sym_n, name_sp);
    if has_body && (all_mod & FN_MOD_EXTERN) != 0 {
        record_diag(db, tok_at(db, lcurly).span, "expected ';' in extern declaration, found '{'");
    }
    var final_ext_n = ext_sym_n;
    if eq_sym >= 0 && inc_i32(eq_sym) < hdr_end && tok_kind(db, inc_i32(eq_sym)) == TOK_STRING {
        final_ext_n = new_node(db, AstKind.StringLit, unquote_span(tok_at(db, inc_i32(eq_sym)).span));
    }
    let fn_id = new_node(db, AstKind.FnDecl, name_sp);
    db.nodes[fn_id].decl_ns_span = ns_sp;
    db.nodes[fn_id].aux_span = ret_span;
    db.nodes[fn_id].flags = legacy_flags;
    db.nodes[fn_id].mod_flags = all_mod;
    db.nodes[fn_id].extra_flags = if is_glob { IDENT_FLAG_GLOBAL_QUAL } else { 0 };
    db.nodes[fn_id].gen_start = gen_s;
    db.nodes[fn_id].gen_count = gen_c;
    db.nodes[fn_id].ret_start = ret_s;
    db.nodes[fn_id].ret_count = ret_c;
    db.nodes[fn_id].dep_msg_node = dep_msg_n;
    db.nodes[fn_id].ext_sym_node = final_ext_n;
    parse_typed_member_list(db, fn_id, AstKind.ParamDecl, inc_i32(lparen), rparen);
    if has_body {
        let rcurly = find_matching_delim(db, lcurly, limit_tok);
        let el = tok_at(db, rcurly).span.line;
        db.nodes[fn_id].end_line = el;
        db.nodes[fn_id].const_val = el as u64;
        append_child(db, fn_id, parse_block_range(db, inc_i32(lcurly), rcurly));
        append_child(db, parent_id, fn_id);
        return inc_i32(rcurly);
    }
    let el = tok_at(db, hdr_end).span.line;
    db.nodes[fn_id].end_line = el;
    db.nodes[fn_id].const_val = el as u64;
    append_child(db, parent_id, fn_id);
    return if semi_before >= 0 { inc_i32(semi_before) } else { hdr_end };
}

fn parse_top_fn(db: CompilerDb&, mod_id: i32, fn_kw_tok: i32, limit_tok: i32, fn_flags: u8) -> i32 {
    var mflags: u16 = 0;
    if (fn_flags & FN_FLAG_RECURSIVE) != 0 { mflags = mflags | FN_MOD_RECURSIVE; }
    if (fn_flags & FN_FLAG_EXTERN) != 0 { mflags = mflags | FN_MOD_EXTERN; }
    return parse_top_fn_ext(db, mod_id, fn_kw_tok, limit_tok, mflags, -1, -1);
}

// A function declaration's qualifiers before `fn`, read in goose v2026.6's
// order (parser.h ParseFnDecl): deprecated and its message, checkfree,
// trusted, export or extern and its string, trusted, checkfree, simd,
// inline, recursive, coro, then `fn` or `thread_fn`; and goose master's
// `pure` directly before an extern's `fn`. Each goose rejects where it
// stands, or with what came before, is goose's error, the first of a
// declaration only, as goose stops at it.
struct FnQuals {
    p:        i32  = 0,
    limit:    i32  = 0,
    flags:    u16  = 0,
    dep_n:    i32  = -1,
    ext_n:    i32  = -1,
    nested:   bool = false,
    in_block: bool = false,
    failed:   bool = false,
}

fn qual_error(db: CompilerDb&, q: FnQuals&, msg: const u8[:]) {
    guard !q.failed else { return; }
    q.failed = true;
    record_diag(db, tok_at(db, q.p).span, msg);
}

fn has_qual(q: const FnQuals&, flag: u16) -> bool {
    return (q.flags & flag) != 0;
}

// A token goose reads as a name (T_IDENT), which a qualifier may precede.
fn is_goose_ident_tok(db: const CompilerDb&, idx: i32) -> bool {
    return is_ident_like(tok_kind(db, idx)) && !is_goose_keyword_tok(db, idx);
}

// goose's AtInline, AtCheckfree, AtTrusted and AtCoro: each word is a
// qualifier only before what may follow it, and a name everywhere else.
fn at_inline_qual(db: const CompilerDb&, p: i32) -> bool {
    let n = tok_kind(db, inc_i32(p));
    return tok_kind(db, p) == TOK_INLINE && (n == TOK_FN || n == TOK_RECURSIVE || n == TOK_THREAD_FN);
}

fn at_checkfree_qual(db: const CompilerDb&, p: i32) -> bool {
    guard tok_kind(db, p) == TOK_CHECKFREE else { return false; }
    let n = tok_kind(db, inc_i32(p));
    if n == TOK_FN || n == TOK_RECURSIVE || n == TOK_THREAD_FN || n == TOK_SIMD || n == TOK_EXTERN { return true; }
    return is_goose_ident_tok(db, inc_i32(p));
}

fn at_trusted_qual(db: const CompilerDb&, p: i32) -> bool {
    guard tok_kind(db, p) == TOK_TRUSTED else { return false; }
    let n = tok_kind(db, inc_i32(p));
    if n == TOK_FN || n == TOK_RECURSIVE || n == TOK_SIMD || n == TOK_EXTERN || n == TOK_EXPORT { return true; }
    return is_goose_ident_tok(db, inc_i32(p));
}

fn at_coro_qual(db: const CompilerDb&, p: i32) -> bool {
    return tok_kind(db, p) == TOK_CORO && tok_kind(db, inc_i32(p)) == TOK_FN;
}

// goose's AtDeprecated: `deprecated`, its message if it has one, then a
// function declaration's next word.
fn at_deprecated_qual(db: const CompilerDb&, p: i32) -> bool {
    guard tok_kind(db, p) == TOK_DEPRECATED else { return false; }
    let a = if tok_kind(db, inc_i32(p)) == TOK_STRING { add_i32(p, 2) } else { inc_i32(p) };
    let k = tok_kind(db, a);
    if k == TOK_FN || k == TOK_RECURSIVE || k == TOK_THREAD_FN || k == TOK_SIMD { return true; }
    if k == TOK_EXTERN || k == TOK_EXPORT { return true; }
    return k == TOK_INLINE || k == TOK_CHECKFREE || k == TOK_TRUSTED || k == TOK_CORO;
}

// Whether a function declaration starts at `p`, as goose's ParseTopDecl and
// ParseStatement decide. `simd for`, goose master's loop, is none.
fn at_fn_decl(db: const CompilerDb&, p: i32) -> bool {
    let k = tok_kind(db, p);
    if k == TOK_FN || k == TOK_THREAD_FN || k == TOK_RECURSIVE || k == TOK_EXPORT || k == TOK_EXTERN { return true; }
    if k == TOK_SIMD { return tok_kind(db, inc_i32(p)) != TOK_FOR; }
    if at_inline_qual(db, p) || at_checkfree_qual(db, p) || at_trusted_qual(db, p) { return true; }
    return at_coro_qual(db, p) || at_deprecated_qual(db, p);
}

// The string after `deprecated`, `export` or `extern`, if there is one.
fn take_qual_string(db: CompilerDb&, q: FnQuals&) -> i32 {
    guard q.p < q.limit && tok_kind(db, q.p) == TOK_STRING else { return -1; }
    let n = new_node(db, AstKind.StringLit, unquote_span(tok_at(db, q.p).span));
    q.p = inc_i32(q.p);
    return n;
}

fn scan_qual_deprecated(db: CompilerDb&, q: FnQuals&) {
    guard at_deprecated_qual(db, q.p) else { return; }
    q.flags = q.flags | FN_MOD_DEPRECATED;
    q.p = inc_i32(q.p);
    q.dep_n = take_qual_string(db, q);
}

fn scan_qual_checkfree(db: CompilerDb&, q: FnQuals&) {
    guard !has_qual(q, FN_MOD_CHECKFREE) && at_checkfree_qual(db, q.p) else { return; }
    q.flags = q.flags | FN_MOD_CHECKFREE;
    q.p = inc_i32(q.p);
}

fn scan_qual_trusted(db: CompilerDb&, q: FnQuals&) {
    guard at_trusted_qual(db, q.p) else { return; }
    if has_qual(q, FN_MOD_TRUSTED) { qual_error(db, q, "trusted repeated in a function declaration"); }
    q.flags = q.flags | FN_MOD_TRUSTED;
    q.p = inc_i32(q.p);
}

fn scan_qual_export(db: CompilerDb&, q: FnQuals&) {
    guard tok_kind(db, q.p) == TOK_EXPORT else { return; }
    if has_qual(q, FN_MOD_EXTERN) { qual_error(db, q, "export fn cannot be extern"); }
    if q.nested { qual_error(db, q, "export fn must be declared at top level"); }
    q.flags = q.flags | FN_MOD_EXPORT;
    q.p = inc_i32(q.p);
    q.ext_n = take_qual_string(db, q);
}

fn scan_qual_extern(db: CompilerDb&, q: FnQuals&) {
    guard tok_kind(db, q.p) == TOK_EXTERN else { return; }
    if has_qual(q, FN_MOD_EXPORT) { qual_error(db, q, "export fn cannot be extern"); }
    if q.in_block { qual_error(db, q, "a declaration in an extern block is written without extern: the block's extern covers it"); }
    if has_qual(q, FN_MOD_EXTERN) { qual_error(db, q, "extern repeated in a function declaration"); }
    if q.nested { qual_error(db, q, "extern fn must be declared at top level"); }
    q.flags = q.flags | FN_MOD_EXTERN;
    q.p = inc_i32(q.p);
    q.ext_n = take_qual_string(db, q);
}

fn check_extern_quals(db: CompilerDb&, q: FnQuals&) {
    guard has_qual(q, FN_MOD_EXTERN) else { return; }
    if has_qual(q, FN_MOD_CHECKFREE) { qual_error(db, q, "extern fn cannot be checkfree: it has no body to check"); }
    if has_qual(q, FN_MOD_TRUSTED) {
        qual_error(db, q, "extern fn cannot be trusted: its linear parameters and results are C's to account for already");
    }
}

fn scan_qual_simd(db: CompilerDb&, q: FnQuals&) {
    guard tok_kind(db, q.p) == TOK_SIMD else { return; }
    if has_qual(q, FN_MOD_EXTERN) { qual_error(db, q, "extern fn cannot be simd: it has no body to compile"); }
    q.flags = q.flags | FN_MOD_SIMD;
    q.p = inc_i32(q.p);
}

fn scan_qual_inline(db: CompilerDb&, q: FnQuals&) {
    guard at_inline_qual(db, q.p) else { return; }
    if has_qual(q, FN_MOD_EXTERN) { qual_error(db, q, "extern fn cannot be inline: it has no body to copy"); }
    if has_qual(q, FN_MOD_EXPORT) { qual_error(db, q, "export fn cannot be inline: its C wrapper calls it"); }
    if has_qual(q, FN_MOD_SIMD) { qual_error(db, q, "simd fn cannot be inline: its callers would run the baseline only"); }
    q.flags = q.flags | FN_MOD_INLINE;
    q.p = inc_i32(q.p);
}

fn scan_qual_recursive(db: CompilerDb&, q: FnQuals&) {
    guard tok_kind(db, q.p) == TOK_RECURSIVE else { return; }
    q.flags = q.flags | FN_MOD_RECURSIVE;
    q.p = inc_i32(q.p);
    if has_qual(q, FN_MOD_INLINE) { qual_error(db, q, "recursive fn cannot be inline"); }
}

fn scan_qual_coro(db: CompilerDb&, q: FnQuals&) {
    guard at_coro_qual(db, q.p) else { return; }
    if has_qual(q, FN_MOD_RECURSIVE) { qual_error(db, q, "coro fn cannot be recursive: its frame holds its whole call tree"); }
    if has_qual(q, FN_MOD_EXTERN) { qual_error(db, q, "extern fn cannot be a coro fn: it has no body to suspend"); }
    if has_qual(q, FN_MOD_EXPORT) { qual_error(db, q, "export fn cannot be a coro fn: C has no frame to resume it with"); }
    if has_qual(q, FN_MOD_INLINE) { qual_error(db, q, "coro fn cannot be inline: what a resume runs is its body already"); }
    if has_qual(q, FN_MOD_SIMD) { qual_error(db, q, "coro fn cannot be simd"); }
    if has_qual(q, FN_MOD_TRUSTED) { qual_error(db, q, "coro fn cannot be trusted"); }
    if q.nested { qual_error(db, q, "coro fn must be declared at top level"); }
    q.flags = q.flags | FN_MOD_CORO;
    q.p = inc_i32(q.p);
}

// `pure` directly before an extern's `fn` (goose master's ParseFnDecl,
// goose_spec.md §7.10), after the other qualifiers. Anywhere else it is a
// name, and before a function's `fn` goose v2026.6's error (scan_qual_fn).
fn scan_qual_pure(db: CompilerDb&, q: FnQuals&) {
    guard is_extern_pure_kw(db, q.p, q.limit, q.flags) else { return; }
    q.flags = q.flags | FN_MOD_PURE;
    q.p = inc_i32(q.p);
}

fn qual_flag_of(k: u8) -> u16 {
    if k == TOK_RECURSIVE { return FN_MOD_RECURSIVE; }
    if k == TOK_EXTERN { return FN_MOD_EXTERN; }
    if k == TOK_INLINE { return FN_MOD_INLINE; }
    if k == TOK_CHECKFREE { return FN_MOD_CHECKFREE; }
    if k == TOK_EXPORT { return FN_MOD_EXPORT; }
    if k == TOK_SIMD { return FN_MOD_SIMD; }
    if k == TOK_DEPRECATED { return FN_MOD_DEPRECATED; }
    if k == TOK_TRUSTED { return FN_MOD_TRUSTED; }
    if k == TOK_CORO { return FN_MOD_CORO; }
    if k == TOK_THREAD_FN { return FN_MOD_THREAD_FN; }
    return 0;
}

// `pure` at `p` before an extern's `fn`: a keyword only there, a name
// anywhere else (goose_spec.md §7.10).
fn is_extern_pure_kw(db: const CompilerDb&, p: i32, limit_tok: i32, mflags: u16) -> bool {
    guard (mflags & FN_MOD_EXTERN) != 0 && tok_kind(db, p) == TOK_IDENT else { return false; }
    guard inc_i32(p) < limit_tok && tok_kind(db, inc_i32(p)) == TOK_FN else { return false; }
    return text_of(db, tok_at(db, p).span) == "pure";
}

// The qualifiers in [start_tok, end_tok), in whatever order they stand.
fn qual_flags_in(db: const CompilerDb&, start_tok: i32, end_tok: i32) -> u16 {
    var flags: u16 = 0;
    for step in sub_i32(end_tok, start_tok) {
        flags = flags | qual_flag_of(tok_kind(db, add_i32(start_tok, step)));
    }
    return flags;
}

// After a word goose rejects before `fn` (`checkfree export fn` in goose
// v2026.6): the declaration's `fn`, past the qualifiers and names before it,
// so that hiss still reads the declaration, which ends where it does; -1 if
// it has none.
fn find_fn_keyword(db: const CompilerDb&, p: i32, limit_tok: i32) -> i32 {
    var q = p;
    for step in 16 {
        guard q < limit_tok else { return -1; }
        let k = tok_kind(db, q);
        if k == TOK_FN || k == TOK_THREAD_FN { return q; }
        let qual = k == TOK_RECURSIVE || k == TOK_EXPORT || k == TOK_EXTERN || k == TOK_SIMD || k == TOK_STRING;
        guard qual || is_ident_like(k) else { return -1; }
        q = inc_i32(q);
    }
    return -1;
}

fn scan_qual_fn(db: CompilerDb&, q: FnQuals&) -> i32 {
    if tok_kind(db, q.p) == TOK_THREAD_FN {
        if has_qual(q, FN_MOD_INLINE) { qual_error(db, q, "thread_fn cannot be inline"); }
        if q.nested { qual_error(db, q, "thread_fn must be declared at top level"); }
        q.flags = q.flags | FN_MOD_THREAD_FN;
        return q.p;
    }
    if tok_kind(db, q.p) == TOK_FN { return q.p; }
    var msg: u8[>..] = [];
    msg.append("expected 'fn' in function declaration, found '");
    msg.append(trim_ascii_ws(text_of(db, tok_at(db, q.p).span)));
    msg.append("'");
    qual_error(db, q, msg[..]);
    let f = find_fn_keyword(db, q.p, q.limit);
    guard f >= 0 else { return -1; }
    q.flags = q.flags | qual_flags_in(db, q.p, inc_i32(f));
    return f;
}

// Qualifiers and `fn` that goose's dispatch does not take for a function
// declaration, as their first word is a name before what follows it
// (`inline extern fn`; `checkfree export fn` in v2026.6): the `fn`, or -1.
fn misplaced_fn_quals(db: const CompilerDb&, cur: i32, limit_tok: i32) -> i32 {
    let k = tok_kind(db, cur);
    let qual = k == TOK_INLINE || k == TOK_CHECKFREE || k == TOK_TRUSTED || k == TOK_CORO || k == TOK_DEPRECATED;
    guard qual else { return -1; }
    return find_fn_keyword(db, cur, limit_tok);
}

// The qualifiers from q.p on; the declaration's `fn` or `thread_fn`, or -1.
fn scan_fn_quals(db: CompilerDb&, q: FnQuals&) -> i32 {
    scan_qual_deprecated(db, q);
    scan_qual_checkfree(db, q);
    scan_qual_trusted(db, q);
    scan_qual_export(db, q);
    scan_qual_extern(db, q);
    scan_qual_trusted(db, q);
    scan_qual_checkfree(db, q);
    check_extern_quals(db, q);
    scan_qual_simd(db, q);
    scan_qual_inline(db, q);
    scan_qual_recursive(db, q);
    scan_qual_coro(db, q);
    scan_qual_pure(db, q);
    return scan_qual_fn(db, q);
}

// Past a function declaration goose rejects and hiss finds no `fn` in.
fn skip_fn_decl(db: const CompilerDb&, cur: i32, limit_tok: i32) -> i32 {
    let sync = find_stmt_semi_or_sync(db, cur, limit_tok);
    return max(inc_i32(cur), if tok_kind(db, sync) == TOK_SEMI { inc_i32(sync) } else { sync });
}

fn collect_fn_flags(db: const CompilerDb&, start_tok: i32, fn_tok: i32) -> u8 {
    var flags: u8 = 0;
    let count = sub_i32(fn_tok, start_tok);
    guard count > 0 else { return 0; }
    for step in count {
        let k = tok_kind(db, add_i32(start_tok, step));
        if k == TOK_RECURSIVE { flags = flags | FN_FLAG_RECURSIVE; }
        if k == TOK_EXTERN { flags = flags | FN_FLAG_EXTERN; }
    }
    return flags;
}

// One member of an extern block, written without `extern` (goose's
// ParseExternBlock), at `p`: past it.
fn parse_extern_member(db: CompilerDb&, blk: i32, p: i32, rcurly: i32) -> i32 {
    var q = FnQuals { p: p, limit: rcurly, flags: FN_MOD_EXTERN, in_block: true, .. };
    if tok_kind(db, p) == TOK_STRING {
        qual_error(db, q, "a member's symbol follows its signature: fn name(...) = \"sym\"; (§7.10)");
    }
    let fn_tok = scan_fn_quals(db, q);
    guard fn_tok >= 0 else { return skip_fn_decl(db, p, rcurly); }
    return max(inc_i32(p), parse_top_fn_ext(db, blk, fn_tok, rcurly, q.flags, q.dep_n, -1));
}

fn parse_extern_block(db: CompilerDb&, mod_id: i32, lcurly: i32, limit_tok: i32, lib_n: i32) -> i32 {
    let rcurly = find_matching_delim(db, lcurly, limit_tok);
    let lib_sp = if lib_n >= 0 { db.nodes[lib_n].span } else { Span { .. } };
    if lib_sp.len <= 0 {
        record_diag(db, tok_at(db, lcurly).span, "an extern block names the library it binds from: extern \"lib\" {");
    }
    let blk = new_node(db, AstKind.ExternBlock, lib_sp);
    var p = inc_i32(lcurly);
    for step in sub_i32(rcurly, p) {
        guard p < rcurly else { break; }
        p = parse_extern_member(db, blk, p, rcurly);
    }
    append_child(db, mod_id, blk);
    return inc_i32(rcurly);
}

// `extern` at the top level: an extern block (`extern "lib" {`), or a
// function declaration with `extern` and its symbol read before the rest.
fn parse_top_extern(db: CompilerDb&, mod_id: i32, cur: i32, limit_tok: i32) -> i32 {
    var q = FnQuals { p: inc_i32(cur), limit: limit_tok, flags: FN_MOD_EXTERN, .. };
    q.ext_n = take_qual_string(db, q);
    if tok_kind(db, q.p) == TOK_LCURLY {
        return parse_extern_block(db, mod_id, q.p, limit_tok, q.ext_n);
    }
    let fn_tok = scan_fn_quals(db, q);
    guard fn_tok >= 0 else { return skip_fn_decl(db, cur, limit_tok); }
    return parse_top_fn_ext(db, mod_id, fn_tok, limit_tok, q.flags, q.dep_n, q.ext_n);
}

fn parse_top_type_alias(db: CompilerDb&, mod_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let semi = find_stmt_semi_or_sync(db, inc_i32(cur), limit_tok);
    let name_sp, ns_sp, is_glob, after_nm = parse_decl_name(db, inc_i32(cur), semi);
    expect_goose_decl_name(db, inc_i32(cur), semi, "type alias");
    let eq = find_top_level_tok(db, after_nm, semi, TOK_ASSIGN);
    let id = new_node(db, AstKind.TypeAlias, name_sp);
    db.nodes[id].decl_ns_span = ns_sp;
    if is_glob { db.nodes[id].flags = IDENT_FLAG_GLOBAL_QUAL; }
    if eq >= after_nm && inc_i32(eq) < semi {
        db.nodes[id].aux_span = span_of_range(db, inc_i32(eq), semi);
    }
    append_child(db, mod_id, id);
    return if tok_kind(db, semi) == TOK_SEMI { inc_i32(semi) } else { semi };
}

fn parse_top_item(db: CompilerDb&, file_id: i32, mod_id: i32, cur: i32, limit_tok: i32) -> i32 {
    let k = tok_kind(db, cur);
    if k == TOK_NAMESPACE {
        let semi = find_stmt_semi_or_sync(db, inc_i32(cur), limit_tok);
        let ns_tok = inc_i32(cur);
        guard ns_tok < semi else { return inc_i32(semi); }
        let ns_span = tok_at(db, ns_tok).span;
        expect_goose_name(db, ns_tok, "namespace declaration");
        let eq_tok = inc_i32(ns_tok);
        if eq_tok < semi && tok_kind(db, eq_tok) == TOK_ASSIGN && inc_i32(eq_tok) < semi {
            let alias_node = new_node(db, AstKind.Namespace, ns_span);
            db.nodes[alias_node].aux_span = span_of_range(db, inc_i32(eq_tok), semi);
            append_child(db, mod_id, alias_node);
            return inc_i32(semi);
        }
        if db.files[file_id].ns_span.len > 0 {
            record_diag(db, ns_span, "duplicate namespace declaration in file");
        }
        db.files[file_id].ns_span = ns_span;
        append_child(db, mod_id, new_node(db, AstKind.Namespace, ns_span));
        return inc_i32(semi);
    }
    if k == TOK_IMPORT { return parse_top_import(db, mod_id, cur, limit_tok); }
    if k == TOK_CONST || k == TOK_LET || k == TOK_VAR || k == TOK_REUSABLE {
        return parse_top_const_or_let(db, mod_id, cur, limit_tok);
    }
    if k == TOK_TYPE { return parse_top_type_alias(db, mod_id, cur, limit_tok); }
    if k == TOK_ENUM { return parse_top_enum(db, mod_id, cur, limit_tok); }
    if k == TOK_STRUCT || (k == TOK_ROOT && tok_kind(db, inc_i32(cur)) == TOK_STRUCT) {
        return parse_top_struct(db, mod_id, cur, limit_tok);
    }
    if k == TOK_EXTERN { return parse_top_extern(db, mod_id, cur, limit_tok); }
    if at_fn_decl(db, cur) {
        var q = FnQuals { p: cur, limit: limit_tok, .. };
        let fn_tok = scan_fn_quals(db, q);
        guard fn_tok >= 0 else { return skip_fn_decl(db, cur, limit_tok); }
        return parse_top_fn_ext(db, mod_id, fn_tok, limit_tok, q.flags, q.dep_n, q.ext_n);
    }
    let misplaced = misplaced_fn_quals(db, cur, limit_tok);
    if misplaced >= 0 {
        record_found_diag(db, cur, "top-level declaration expected");
        return parse_top_fn_ext(db, mod_id, misplaced, limit_tok, qual_flags_in(db, cur, inc_i32(misplaced)), -1, -1);
    }
    let sync = find_stmt_semi_or_sync(db, cur, limit_tok);
    let haz_sp = span_of_range(db, cur, sync);
    let haz = new_node(db, AstKind.UnresolvedHazard, haz_sp);
    db.nodes[haz].aux_span = put_text(db, "unrecognized top-level declaration");
    append_child(db, mod_id, haz);
    return max(inc_i32(cur), if tok_kind(db, sync) == TOK_SEMI { inc_i32(sync) } else { sync });
}

fn parse_module(db: CompilerDb&, file_id: i32) -> bool {
    guard file_id >= 0 && file_id < db.files.len else { return false; }
    let tok_start = db.files[file_id].tok_start;
    let tok_count = db.files[file_id].tok_count;
    let limit_tok = add_i32(tok_start, tok_count);
    let mod_span = span_of_range(db, tok_start, limit_tok);
    let mod_id = new_node(db, AstKind.Module, mod_span);
    db.files[file_id].root_node = mod_id;

    var cur = tok_start;
    let bound = inc_i32(tok_count);
    for step in bound {
        guard cur < limit_tok else { break; }
        let next_cur = parse_top_item(db, file_id, mod_id, cur, limit_tok);
        cur = max(inc_i32(cur), next_cur);
    }
    return true;
}
