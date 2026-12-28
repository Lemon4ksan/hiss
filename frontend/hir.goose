// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Syntax-directed symbol, UFCS, cast-mode, and root-parameter alias resolver.

import std;
import model.db;
import config.loader;

fn digit_val(b: u8) -> u64, bool {
    if b >= '0' && b <= '9' { return sub_u64(b, '0'), true; }
    if b >= 'a' && b <= 'f' { return add_u64(10, sub_u64(b, 'a')), true; }
    if b >= 'A' && b <= 'F' { return add_u64(10, sub_u64(b, 'A')), true; }
    return 0, false;
}

fn parse_u64_radix(s: const u8[:], base: u64) -> u64, bool {
    var acc:     u64  = 0;
    var digits:  i32  = 0;
    var prev_us: bool = false;
    let max_u64: u64 = 18446744073709551615;
    for i in s.len {
        let b = s[i];
        if b == '_' {
            guard digits > 0 && !prev_us else { return 0, false; }
            prev_us = true;
            continue;
        }
        let d, ok = digit_val(b);
        guard ok && d < base else { return 0, false; }
        guard acc <= (max_u64 - d) / base else { return 0, false; }
        acc = add_u64(mul_u64(acc, base), d);
        prev_us = false;
        digits = inc_i32(digits);
    }
    return acc, digits > 0 && !prev_us;
}

fn eval_int_literal_str(raw: const u8[:]) -> u64, bool {
    let s = trim_ascii_ws(raw);
    guard s.len > 0 else { return 0, false; }
    if s.len > 2 && (slice_starts_with(s, "0x") || slice_starts_with(s, "0X")) {
        return parse_u64_radix(s[2..], 16);
    }
    if s.len > 2 && (slice_starts_with(s, "0b") || slice_starts_with(s, "0B")) {
        return parse_u64_radix(s[2..], 2);
    }
    return parse_u64_radix(s, 10);
}

fn eval_char_literal_str(raw: const u8[:]) -> u64, bool {
    let s = trim_ascii_ws(raw);
    guard s.len >= 3 && s[0] == '\'' && s[dec_i64(s.len)] == '\'' else { return 0, false; }
    if s[1] != '\\' {
        if s.len == 3 { return s[1], true; }
        return 0, false;
    }
    guard s.len >= 4 else { return 0, false; }
    let e = s[2];
    if e == 'n' { return 10, true; }
    if e == 't' { return 9, true; }
    if e == 'r' { return 13, true; }
    if e == '0' { return 0, true; }
    if e == '\\' { return 92, true; }
    if e == '\'' { return 39, true; }
    if e == '"' { return 34, true; }
    if e == 'x' && s.len == 6 {
        let hi, ok0 = digit_val(s[3]);
        let lo, ok1 = digit_val(s[4]);
        guard ok0 && ok1 else { return 0, false; }
        return add_u64(shl_u64(hi, 4), lo), true;
    }
    return 0, false;
}

fn eval_const_bin_op(op: u8, lv: u64, rv: u64) -> u64, bool {
    if op == TOK_SHL { return shl_u64(lv, rv), true; }
    if op == TOK_SHR { return lv >> rv, true; }
    if op == TOK_PIPE { return lv | rv, true; }
    if op == TOK_AMP { return lv & rv, true; }
    if op == TOK_CARET { return lv ^ rv, true; }
    if op == TOK_PLUS { return add_u64(lv, rv), true; }
    if op == TOK_MINUS { return sub_u64(lv, rv), true; }
    if op == TOK_MUL { return mul_u64(lv, rv), true; }
    if op == TOK_DIV {
        if rv != 0 { return lv / rv, true; }
        return 0, false;
    }
    if op == TOK_MOD {
        if rv != 0 { return lv % rv, true; }
        return 0, false;
    }
    return 0, false;
}

fn eval_const_leaf(db: CompilerDb&, node_id: i32) -> u64, bool {
    let kind = db.nodes[node_id].kind;
    if kind == AstKind.IntLit {
        let v, ok = eval_int_literal_str(text_of(db, db.nodes[node_id].span));
        if ok {
            db.nodes[node_id].const_val = v;
            db.nodes[node_id].has_const = true;
        }
        return v, ok;
    }
    if kind == AstKind.CharLit {
        let v, ok = eval_char_literal_str(text_of(db, db.nodes[node_id].span));
        if ok {
            db.nodes[node_id].const_val = v;
            db.nodes[node_id].has_const = true;
        }
        return v, ok;
    }
    if kind == AstKind.BoolLit {
        return db.nodes[node_id].const_val, db.nodes[node_id].has_const;
    }
    if kind == AstKind.Ident {
        let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
        let sym_id = find_symbol_in_file(db, db.nodes[node_id].span.file_id, name);
        if sym_id >= 0 && sym_id < db.symbols.len && db.symbols[sym_id].has_const && db.symbols[sym_id].is_const_global {
            return db.symbols[sym_id].const_val, true;
        }
    }
    return 0, false;
}

recursive fn eval_simple_const_node(db: CompilerDb&, node_id: i32) -> u64, bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return 0, false; }
    if db.nodes[node_id].has_const {
        return db.nodes[node_id].const_val, true;
    }
    let kind = db.nodes[node_id].kind;
    if kind == AstKind.CastExpr {
        return eval_simple_const_node(db, db.nodes[node_id].first);
    }
    if kind == AstKind.UnaryExpr {
        let v, ok = eval_simple_const_node(db, db.nodes[node_id].first);
        guard ok else { return 0, false; }
        let op = db.nodes[node_id].op_tok;
        if op == TOK_MINUS { return sub_u64(0, v), true; }
        if op == TOK_TILDE { return ~v, true; }
        if op == TOK_BANG {
            if v == 0 { return 1, true; }
            return 0, true;
        }
        return 0, false;
    }
    if kind == AstKind.BinaryExpr {
        let c0 = db.nodes[node_id].first;
        let c1 = if c0 >= 0 && c0 < db.nodes.len { db.nodes[c0].next } else { -1 };
        let lv, ok_l = eval_simple_const_node(db, c0);
        let rv, ok_r = eval_simple_const_node(db, c1);
        guard ok_l && ok_r else { return 0, false; }
        return eval_const_bin_op(db.nodes[node_id].op_tok, lv, rv);
    }
    return eval_const_leaf(db, node_id);
}

fn effective_decl_ns(db: const CompilerDb&, file_ns: const u8[:], node_id: i32) -> const u8[:] {
    // A function keeps a written `::name` in extra_flags: its flags are
    // FN_FLAG_*, and FN_FLAG_EXTERN has IDENT_FLAG_GLOBAL_QUAL's bit.
    let glob_in_flags = db.nodes[node_id].kind != AstKind.FnDecl
        && (db.nodes[node_id].flags & IDENT_FLAG_GLOBAL_QUAL) != 0;
    if (db.nodes[node_id].extra_flags & IDENT_FLAG_GLOBAL_QUAL) != 0 || glob_in_flags {
        return "";
    }
    let explicit_ns = trim_ascii_ws(text_of(db, db.nodes[node_id].decl_ns_span));
    if explicit_ns.len > 0 { return explicit_ns; }
    return file_ns;
}

fn make_qualified_span(db: CompilerDb&, ns: const u8[:], name_span: Span) -> Span {
    let name = trim_ascii_ws(text_of(db, name_span));
    guard ns.len > 0 else { return name_span; }
    var qbuf: u8[>..] = [];
    qbuf.append(ns);
    qbuf.append("::");
    qbuf.append(name);
    return put_text_at(db, qbuf[..], name_span.file_id, name_span.line, name_span.col);
}

fn resolve_type_with_enums(db: CompilerDb&, file_id: i32, raw_type: const u8[:]) -> ValType, bool {
    let vt, is_ref = classify_val_type(raw_type);
    if vt == ValType.StructVal {
        let base_raw, _ = strip_ref_suffix(trim_ascii_ws(raw_type));
        let base = if slice_starts_with(base_raw, "const ") {
            trim_ascii_ws(base_raw[6..])
        } else {
            base_raw
        };
        let sym_id = find_symbol_in_file(db, file_id, base);
        if sym_id >= 0 && sym_id < db.symbols.len && db.symbols[sym_id].kind == SymKind.EnumSym {
            return ValType.EnumVal, is_ref;
        }
    }
    return vt, is_ref;
}

fn register_const_or_let_top(db: CompilerDb&, ns: const u8[:], node_id: i32) {
    let eff_ns = effective_decl_ns(db, ns, node_id);
    let name_sp = db.nodes[node_id].span;
    let qual_sp = make_qualified_span(db, eff_ns, name_sp);
    let type_sp = db.nodes[node_id].aux_span;
    let vt, is_ref = resolve_type_with_enums(db, type_sp.file_id, text_of(db, type_sp));
    let is_var_global = db.nodes[node_id].kind == AstKind.LetDecl && db.nodes[node_id].op_tok == TOK_VAR;
    let is_const_g = !is_var_global;
    var val:   u64  = 0;
    var has_c: bool = false;
    if is_const_g {
        val, has_c = eval_simple_const_node(db, db.nodes[node_id].first);
    }
    db.nodes[node_id].val_type = vt;
    db.nodes[node_id].const_val = val;
    db.nodes[node_id].has_const = has_c;
    let sym_id = add_symbol(db, Symbol {
        kind:            SymKind.ConstSym,
        name_span:       name_sp,
        qual_span:       qual_sp,
        type_span:       type_sp,
        decl_node:       node_id,
        val_type:        vt,
        is_ref_mut:      is_ref,
        is_var:          is_var_global,
        is_const_global: is_const_g,
        const_val:       val,
        has_const:       has_c,
        span:            name_sp,
        ..
    });
    db.nodes[node_id].ref_sym = sym_id;
}

fn register_enum_variants(db: CompilerDb&, enum_id: i32, qual_enum: Span) {
    var v = db.nodes[enum_id].first;
    for step in db.nodes.len {
        guard v >= 0 && v < db.nodes.len else { break; }
        let v_sp = db.nodes[v].span;
        var qbuf: u8[>..] = [];
        qbuf.append(trim_ascii_ws(text_of(db, qual_enum)));
        qbuf.push('.');
        qbuf.append(trim_ascii_ws(text_of(db, v_sp)));
        let v_qual = put_text_at(db, qbuf[..], v_sp.file_id, v_sp.line, v_sp.col);
        let vsym = add_symbol(db, Symbol {
            kind:      SymKind.VariantSym,
            name_span: v_sp,
            qual_span: v_qual,
            decl_node: v,
            val_type:  ValType.EnumVal,
            ty_sym:    db.nodes[enum_id].ref_sym,
            span:      v_sp,
            ..
        });
        db.nodes[v].ref_sym = vsym;
        var pf = db.nodes[v].first;
        for pstep in db.nodes.len {
            guard pf >= 0 && pf < db.nodes.len else { break; }
            let f_vt, _ = resolve_type_with_enums(db, db.nodes[pf].aux_span.file_id, text_of(db, db.nodes[pf].aux_span));
            db.nodes[pf].val_type = f_vt;
            pf = db.nodes[pf].next;
        }
        v = db.nodes[v].next;
    }
}

fn register_type_decl_top(db: CompilerDb&, ns: const u8[:], node_id: i32, sk: SymKind, vt: ValType) {
    let eff_ns = effective_decl_ns(db, ns, node_id);
    let name_sp = db.nodes[node_id].span;
    let qual_sp = make_qualified_span(db, eff_ns, name_sp);
    // A type alias's symbol holds the type it names (`type Meters = i64;`),
    // which parse_type_desc reads through it.
    let sym_id = add_symbol(db, Symbol {
        kind:      sk,
        name_span: name_sp,
        qual_span: qual_sp,
        type_span: if sk == SymKind.TypeAliasSym { db.nodes[node_id].aux_span } else { Span { .. } },
        decl_node: node_id,
        val_type:  vt,
        span:      name_sp,
        ..
    });
    db.nodes[node_id].ref_sym = sym_id;
    db.nodes[node_id].val_type = vt;
    if sk == SymKind.StructSym {
        var f = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard f >= 0 && f < db.nodes.len else { break; }
            let f_vt, _ = resolve_type_with_enums(db, db.nodes[f].aux_span.file_id, text_of(db, db.nodes[f].aux_span));
            db.nodes[f].val_type = f_vt;
            let fsym = add_symbol(db, Symbol {
                kind:      SymKind.FieldSym,
                name_span: db.nodes[f].span,
                qual_span: db.nodes[f].span,
                type_span: db.nodes[f].aux_span,
                decl_node: f,
                val_type:  f_vt,
                ty_sym:    sym_id,
                span:      db.nodes[f].span,
                ..
            });
            db.nodes[f].ref_sym = fsym;
            f = db.nodes[f].next;
        }
    } else if sk == SymKind.EnumSym {
        register_enum_variants(db, node_id, qual_sp);
    }
}

fn register_fn_top(db: CompilerDb&, ns: const u8[:], cur: i32, is_imported: bool) {
    let eff_ns = effective_decl_ns(db, ns, cur);
    let name_sp = db.nodes[cur].span;
    if is_imported && eff_ns.len == 0 && trim_ascii_ws(text_of(db, name_sp)) == "main" {
        return;
    }
    let qual_sp = make_qualified_span(db, eff_ns, name_sp);
    let sym_id = add_symbol(db, Symbol {
        kind:      SymKind.FnSym,
        name_span: name_sp,
        qual_span: qual_sp,
        type_span: db.nodes[cur].aux_span,
        decl_node: cur,
        mod_flags: db.nodes[cur].mod_flags,
        span:      name_sp,
        ..
    });
    db.nodes[cur].ref_sym = sym_id;
}

fn register_module_items(db: CompilerDb&, file_id: i32, any_target: bool) {
    guard file_id >= 0 && file_id < db.files.len else { return; }
    let mod_id = db.files[file_id].root_node;
    guard mod_id >= 0 && mod_id < db.nodes.len else { return; }
    let is_imported = any_target && !db.files[file_id].is_target;
    let ns = trim_ascii_ws(text_of(db, db.files[file_id].ns_span));
    var cur = db.nodes[mod_id].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if k == AstKind.ConstDecl || k == AstKind.LetDecl {
            register_const_or_let_top(db, ns, cur);
        } else if k == AstKind.EnumDecl {
            register_type_decl_top(db, ns, cur, SymKind.EnumSym, ValType.EnumVal);
        } else if k == AstKind.StructDecl {
            register_type_decl_top(db, ns, cur, SymKind.StructSym, ValType.StructVal);
        } else if k == AstKind.TypeAlias {
            register_type_decl_top(db, ns, cur, SymKind.TypeAliasSym, ValType.Unknown);
        } else if k == AstKind.FnDecl {
            register_fn_top(db, ns, cur, is_imported);
        } else if k == AstKind.ExternBlock {
            var ef = db.nodes[cur].first;
            for estep in db.nodes.len {
                guard ef >= 0 && ef < db.nodes.len else { break; }
                if db.nodes[ef].kind == AstKind.FnDecl {
                    register_fn_top(db, ns, ef, false);
                }
                ef = db.nodes[ef].next;
            }
        }
        cur = db.nodes[cur].next;
    }
}

fn eval_pending_consts(db: CompilerDb&) {
    for pass in 16 {
        var changed = false;
        for i in db.symbols.len {
            let idx = i as i32;
            if db.symbols[idx].kind == SymKind.ConstSym
                && db.symbols[idx].is_const_global
                && !db.symbols[idx].has_const {
                let dn = db.symbols[idx].decl_node;
                if dn >= 0 && dn < db.nodes.len {
                    let val, ok = eval_simple_const_node(db, db.nodes[dn].first);
                    if ok {
                        db.symbols[idx].const_val = val;
                        db.symbols[idx].has_const = true;
                        db.nodes[dn].const_val = val;
                        db.nodes[dn].has_const = true;
                        changed = true;
                    }
                }
            }
        }
        if !changed { return; }
    }
}

struct ScopeCtx {
    active: i32[>..]&,
    marks:  i32[>..<]&,
    depth:  i32 = 0,
}

fn scope_enter(sc: ScopeCtx&) {
    sc.marks.push(sc.active.len as i32);
    sc.depth = inc_i32(sc.depth);
}

fn scope_leave(sc: ScopeCtx&) {
    guard sc.marks.len > 0 else { return; }
    let mark = sc.marks[dec_i64(sc.marks.len)];
    sc.marks.pop();
    if mark >= 0 && mark <= sc.active.len {
        sc.active.resize(mark);
    }
    if sc.depth > 0 { sc.depth = dec_i32(sc.depth); }
}

fn find_active_symbol(db: const CompilerDb&, sc: const ScopeCtx&, name: const u8[:]) -> i32 {
    guard name.len > 0 else { return -1; }
    let count = sc.active.len;
    for step in count {
        let idx = sc.active[dec_i64(sub_i64(count, step))];
        if sym_matches_name(db, idx, name) {
            return idx;
        }
    }
    return -1;
}

fn lookup_scoped_or_global(db: CompilerDb&, sc: const ScopeCtx&, file_id: i32, name: const u8[:]) -> i32 {
    guard name.len > 0 else { return -1; }
    if slice_starts_with(name, "::") && name.len > 2 {
        return find_symbol_global(db, name[2..]);
    }
    let local = find_active_symbol(db, sc, name);
    if local >= 0 { return local; }
    if file_id >= 0 && file_id < db.files.len && slice_find(name, "::") < 0 {
        let ns = trim_ascii_ws(text_of(db, db.files[file_id].ns_span));
        if ns.len > 0 {
            var qbuf: u8[>..] = [];
            qbuf.append(ns);
            qbuf.append("::");
            qbuf.append(name);
            let qsym = find_symbol(db, qbuf[..]);
            if qsym >= 0 { return qsym; }
        }
    }
    return find_symbol_in_file(db, file_id, name);
}

fn resolve_root_param_from_rhs(db: CompilerDb&, sc: const ScopeCtx&, rhs_id: i32) -> i32 {
    guard rhs_id >= 0 && rhs_id < db.nodes.len else { return -1; }
    let rk = db.nodes[rhs_id].kind;
    let base_id = if rk == AstKind.SliceExpr || rk == AstKind.IndexExpr || rk == AstKind.FieldExpr {
        db.nodes[rhs_id].first
    } else {
        rhs_id
    };
    guard base_id >= 0 && base_id < db.nodes.len else { return -1; }
    let base_name = trim_ascii_ws(text_of(db, db.nodes[base_id].span));
    let sym_id = find_active_symbol(db, sc, base_name);
    guard sym_id >= 0 && sym_id < db.symbols.len else { return -1; }
    if db.symbols[sym_id].kind == SymKind.ParamSym {
        return sym_id;
    }
    return db.symbols[sym_id].root_param;
}

fn primary_let_name_span(db: const CompilerDb&, lhs_span: Span) -> Span {
    let raw = text_of(db, lhs_span);
    let comma_idx = slice_find(raw, ",");
    guard comma_idx > 0 else { return lhs_span; }
    return Span {
        file_id: lhs_span.file_id,
        at:      lhs_span.at,
        len:     comma_idx as i32,
        line:    lhs_span.line,
        col:     lhs_span.col,
    };
}

fn find_fn_sym_by_arity(db: const CompilerDb&, name: const u8[:], argc: i32) -> i32 {
    if slice_starts_with(name, "::") && name.len > 2 {
        let bare = name[2..];
        for i in db.symbols.len {
            let idx = i as i32;
            if db.symbols[idx].kind == SymKind.FnSym
                && trim_ascii_ws(text_of(db, db.symbols[idx].qual_span)) == bare
                && fn_accepts_argc(db, db.symbols[idx].decl_node, argc) {
                return idx;
            }
        }
        return -1;
    }
    let h = hash(name);
    let e = db.sym_index.get(h);
    if e != null {
        var cur: i32 = e;
        if cur >= 0 {
            for step in db.symbols.len {
                guard cur >= 0 && cur < db.symbols.len else { break; }
                if db.symbols[cur].kind == SymKind.FnSym
                    && sym_matches_name(db, cur, name)
                    && fn_accepts_argc(db, db.symbols[cur].decl_node, argc) {
                    return cur;
                }
                let nxt = db.symbols[cur].next_overload;
                if nxt <= cur { break; }
                cur = nxt;
            }
            return -1;
        }
    }
    for i in db.symbols.len {
        let idx = i as i32;
        if db.symbols[idx].kind == SymKind.FnSym && sym_matches_name(db, idx, name) {
            if fn_accepts_argc(db, db.symbols[idx].decl_node, argc) {
                return idx;
            }
        }
    }
    return -1;
}

fn resolve_ufcs_or_call(db: CompilerDb&, node_id: i32) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let fid = db.nodes[node_id].span.file_id;
    let argc = count_call_args(db, node_id);
    var resolved: u8[>..] = [];
    let lookup = if resolve_ns_alias_dyn(db, fid, name, resolved) { resolved[..] } else { name };
    if fid >= 0 && fid < db.files.len && slice_find(lookup, "::") < 0 {
        let ns = trim_ascii_ws(text_of(db, db.files[fid].ns_span));
        if ns.len > 0 {
            var qbuf: u8[>..] = [];
            qbuf.append(ns);
            qbuf.append("::");
            qbuf.append(lookup);
            let ns_hit = find_fn_sym_by_arity(db, qbuf[..], argc);
            if ns_hit >= 0 {
                db.nodes[node_id].ref_sym = ns_hit;
                return;
            }
        }
    }
    let by_arity = find_fn_sym_by_arity(db, lookup, argc);
    if by_arity >= 0 {
        db.nodes[node_id].ref_sym = by_arity;
        return;
    }
    let sym_id = find_symbol(db, lookup);
    if sym_id >= 0 {
        db.nodes[node_id].ref_sym = sym_id;
    }
}

fn normalize_cast_node(db: CompilerDb&, node_id: i32) {
    let raw_ty = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    let vt, _ = resolve_type_with_enums(db, db.nodes[node_id].aux_span.file_id, raw_ty);
    db.nodes[node_id].val_type = vt;
}

fn push_local_sym(db: CompilerDb&, sc: ScopeCtx&, sp: Span, decl_n: i32, vt: ValType, is_rebind: bool, is_var: bool, root_p: i32) -> i32 {
    let lsym = add_symbol(db, Symbol {
        kind:        SymKind.LocalSym,
        name_span:   sp,
        qual_span:   sp,
        decl_node:   decl_n,
        val_type:    vt,
        is_ref_mut:  is_rebind,
        is_var:      is_var,
        scope_depth: sc.depth,
        root_param:  root_p,
        span:        sp,
        ..
    });
    sc.active.push(lsym);
    return lsym;
}

fn resolve_let_node(db: CompilerDb&, sc: ScopeCtx&, cur: i32) {
    let rhs_id = db.nodes[cur].first;
    let is_rebind = db.nodes[cur].op_tok == TOK_REBIND;
    let is_var = db.nodes[cur].op_tok == TOK_VAR;
    let rhs_k = if rhs_id >= 0 && rhs_id < db.nodes.len { db.nodes[rhs_id].kind } else { AstKind.Ident };
    let root_p = if is_rebind || rhs_k == AstKind.SliceExpr || rhs_k == AstKind.IndexExpr {
        resolve_root_param_from_rhs(db, sc, rhs_id)
    } else {
        -1
    };
    let ec = db.nodes[cur].extra_count;
    if (db.nodes[cur].extra_flags & LET_FLAG_MULTI) != 0 && ec > 0 {
        var b = db.nodes[cur].extra_start;
        var first_sym: i32 = -1;
        for step in ec {
            guard b >= 0 && b < db.nodes.len else { break; }
            let lsym = push_local_sym(db, sc, db.nodes[b].span, cur, ValType.Unknown, is_rebind, is_var, root_p);
            db.nodes[b].ref_sym = lsym;
            if first_sym < 0 { first_sym = lsym; }
            b = db.nodes[b].next;
        }
        db.nodes[cur].ref_sym = first_sym;
        return;
    }
    let p_span = primary_let_name_span(db, db.nodes[cur].span);
    let lsym = push_local_sym(db, sc, p_span, cur, db.nodes[cur].val_type, is_rebind, is_var, root_p);
    db.nodes[cur].ref_sym = lsym;
}

fn resolve_ident_node(db: CompilerDb&, sc: const ScopeCtx&, cur: i32) {
    let name = trim_ascii_ws(text_of(db, db.nodes[cur].span));
    let sym_id = lookup_scoped_or_global(db, sc, db.nodes[cur].span.file_id, name);
    guard sym_id >= 0 && sym_id < db.symbols.len else { return; }
    db.nodes[cur].ref_sym = sym_id;
    db.nodes[cur].val_type = db.symbols[sym_id].val_type;
    if db.symbols[sym_id].has_const && db.symbols[sym_id].is_const_global {
        db.nodes[cur].const_val = db.symbols[sym_id].const_val;
        db.nodes[cur].has_const = true;
    }
}

fn register_for_binders(db: CompilerDb&, sc: ScopeCtx&, for_id: i32) {
    let ec = db.nodes[for_id].extra_count;
    if ec > 0 {
        var b = db.nodes[for_id].extra_start;
        for step in ec {
            guard b >= 0 && b < db.nodes.len else { break; }
            let nm = trim_ascii_ws(text_of(db, db.nodes[b].span));
            if nm.len > 0 && nm != "_" {
                let vt, _ = resolve_type_with_enums(db, db.nodes[b].aux_span.file_id, text_of(db, db.nodes[b].aux_span));
                let lsym = push_local_sym(db, sc, db.nodes[b].span, b, vt, (db.nodes[b].extra_flags & PARAM_FLAG_VAR) != 0, false, -1);
                db.nodes[b].ref_sym = lsym;
            }
            b = db.nodes[b].next;
        }
        return;
    }
    let raw = trim_ascii_ws(text_of(db, db.nodes[for_id].span));
    if raw.len > 0 && raw != "_" {
        let p_sp = primary_let_name_span(db, db.nodes[for_id].span);
        push_local_sym(db, sc, p_sp, for_id, ValType.Unknown, false, false, -1);
    }
}

fn register_pat_binders(db: CompilerDb&, sc: ScopeCtx&, pat_id: i32) {
    guard pat_id >= 0 && pat_id < db.nodes.len else { return; }
    if db.nodes[pat_id].kind == AstKind.PatVariant && db.nodes[pat_id].aux_span.len > 0 {
        let is_ref = (db.nodes[pat_id].extra_flags & PAT_FLAG_REF_BIND) != 0;
        let lsym = push_local_sym(db, sc, db.nodes[pat_id].aux_span, pat_id, ValType.Unknown, is_ref, false, -1);
        db.nodes[pat_id].ref_sym = lsym;
    }
}

fn register_generic_params_in_scope(db: CompilerDb&, sc: ScopeCtx&, fn_id: i32) {
    let gs = db.nodes[fn_id].gen_start;
    let gc = db.nodes[fn_id].gen_count;
    for i in gc {
        let gid = add_i32(gs, i);
        guard gid >= 0 && gid < db.nodes.len && db.nodes[gid].kind == AstKind.GenericParam else { break; }
        let gsym = add_symbol(db, Symbol {
            kind:        SymKind.TypeParamSym,
            name_span:   db.nodes[gid].span,
            qual_span:   db.nodes[gid].span,
            type_span:   db.nodes[gid].aux_span,
            decl_node:   gid,
            scope_depth: sc.depth,
            span:        db.nodes[gid].span,
            ..
        });
        db.nodes[gid].ref_sym = gsym;
        sc.active.push(gsym);
    }
}

recursive fn resolve_body_subtree(db: CompilerDb&, sc: ScopeCtx&, cur: i32) {
    guard cur >= 0 && cur < db.nodes.len else { return; }
    let k = db.nodes[cur].kind;
    if k == AstKind.Block || k == AstKind.BlockExpr || k == AstKind.TrailingBlock {
        scope_enter(sc);
        var ch = db.nodes[cur].first;
        for step in db.nodes.len {
            guard ch >= 0 && ch < db.nodes.len else { break; }
            resolve_body_subtree(db, sc, ch);
            ch = db.nodes[ch].next;
        }
        scope_leave(sc);
        return;
    }
    if k == AstKind.LetDecl {
        resolve_body_subtree(db, sc, db.nodes[cur].first);
        resolve_let_node(db, sc, cur);
        return;
    }
    if k == AstKind.AssignStmt {
        var ch = db.nodes[cur].first;
        for step in db.nodes.len {
            guard ch >= 0 && ch < db.nodes.len else { break; }
            resolve_body_subtree(db, sc, ch);
            ch = db.nodes[ch].next;
        }
        if (db.nodes[cur].flags & ASSIGN_FLAG_MULTI) != 0 && db.nodes[cur].extra_count > 0 {
            var t = db.nodes[cur].extra_start;
            for step in db.nodes[cur].extra_count {
                guard t >= 0 && t < db.nodes.len else { break; }
                resolve_body_subtree(db, sc, t);
                t = db.nodes[t].next;
            }
        } else {
            let lhs_nm = trim_ascii_ws(text_of(db, db.nodes[cur].span));
            db.nodes[cur].ref_sym = lookup_scoped_or_global(db, sc, db.nodes[cur].span.file_id, lhs_nm);
        }
        return;
    }
    if k == AstKind.ForStmt {
        let flags = db.nodes[cur].flags;
        let c0 = db.nodes[cur].first;
        let body = if (flags & FOR_FLAG_TWO_ARG) != 0 && c0 >= 0 {
            let c1 = db.nodes[c0].next;
            resolve_body_subtree(db, sc, c0);
            resolve_body_subtree(db, sc, c1);
            if c1 >= 0 { db.nodes[c1].next } else { -1 }
        } else {
            resolve_body_subtree(db, sc, c0);
            if c0 >= 0 { db.nodes[c0].next } else { -1 }
        };
        scope_enter(sc);
        register_for_binders(db, sc, cur);
        resolve_body_subtree(db, sc, body);
        scope_leave(sc);
        return;
    }
    if k == AstKind.MatchArm {
        scope_enter(sc);
        if db.nodes[cur].extra_count > 0 {
            register_pat_binders(db, sc, db.nodes[cur].extra_start);
        }
        resolve_body_subtree(db, sc, db.nodes[cur].first);
        scope_leave(sc);
        return;
    }
    if k == AstKind.FnDecl {
        let fsym = add_symbol(db, Symbol {
            kind:      SymKind.FnSym,
            name_span: db.nodes[cur].span,
            qual_span: db.nodes[cur].span,
            type_span: db.nodes[cur].aux_span,
            decl_node: cur,
            mod_flags: db.nodes[cur].mod_flags,
            span:      db.nodes[cur].span,
            ..
        });
        db.nodes[cur].ref_sym = fsym;
        sc.active.push(fsym);
        scope_enter(sc);
        register_generic_params_in_scope(db, sc, cur);
        let _, _, body_id = register_fn_params(db, sc, cur);
        resolve_body_subtree(db, sc, body_id);
        scope_leave(sc);
        return;
    }
    var ch = db.nodes[cur].first;
    for step in db.nodes.len {
        guard ch >= 0 && ch < db.nodes.len else { break; }
        resolve_body_subtree(db, sc, ch);
        ch = db.nodes[ch].next;
    }
    if k == AstKind.UfcsCallExpr || k == AstKind.CallExpr {
        resolve_ufcs_or_call(db, cur);
    } else if k == AstKind.CastExpr {
        normalize_cast_node(db, cur);
    } else if k == AstKind.Ident {
        resolve_ident_node(db, sc, cur);
    } else if k == AstKind.StructLit {
        let tname = trim_ascii_ws(text_of(db, db.nodes[cur].span));
        db.nodes[cur].ref_sym = lookup_scoped_or_global(db, sc, db.nodes[cur].span.file_id, tname);
    } else if k == AstKind.ReturnStmt && (db.nodes[cur].flags & RET_FLAG_FROM) != 0 {
        let tname = trim_ascii_ws(text_of(db, db.nodes[cur].aux_span));
        db.nodes[cur].ref_sym = find_symbol_in_file(db, db.nodes[cur].aux_span.file_id, tname);
    }
}

fn register_fn_params(db: CompilerDb&, sc: ScopeCtx&, fn_id: i32) -> i32, i32, i32 {
    let param_start = db.symbols.len as i32;
    var param_count: i32 = 0;
    var body_id:     i32 = -1;
    var child = db.nodes[fn_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let p_sp = db.nodes[child].span;
            let ty_sp = db.nodes[child].aux_span;
            let vt, is_ref = resolve_type_with_enums(db, ty_sp.file_id, text_of(db, ty_sp));
            let is_var = (db.nodes[child].extra_flags & PARAM_FLAG_VAR) != 0;
            let psym = add_symbol(db, Symbol {
                kind:        SymKind.ParamSym,
                name_span:   p_sp,
                qual_span:   p_sp,
                type_span:   ty_sp,
                decl_node:   child,
                val_type:    vt,
                is_ref_mut:  is_ref,
                is_var:      is_var,
                scope_depth: sc.depth,
                span:        p_sp,
                ..
            });
            db.nodes[child].val_type = vt;
            db.nodes[child].ref_sym = psym;
            sc.active.push(psym);
            param_count = inc_i32(param_count);
        } else if db.nodes[child].kind == AstKind.Block {
            body_id = child;
        }
        child = db.nodes[child].next;
    }
    return param_start, param_count, body_id;
}

fn cfg_has_explicit_fn_filter(cfg: const Config&) -> bool {
    guard cfg.functions.len > 0 else { return false; }
    for i in cfg.functions.len {
        let pat = cfg.functions[i][..];
        if pat.len > 0 && pat != "*" { return true; }
    }
    return false;
}

fn fn_matches_config(cfg: const Config&, fn_name: const u8[:]) -> bool {
    for e_idx in cfg.exclude.len {
        let ex = cfg.exclude[e_idx][..];
        if ex.len > 0 && glob_match(ex, fn_name) {
            return false;
        }
    }
    guard cfg.functions.len > 0 else { return true; }
    for f_idx in cfg.functions.len {
        let pat = cfg.functions[f_idx][..];
        if pat.len > 0 && glob_match(pat, fn_name) {
            return true;
        }
    }
    return false;
}

fn file_has_matching_fn(db: const CompilerDb&, cfg: const Config&, mod_id: i32) -> bool {
    guard mod_id >= 0 && mod_id < db.nodes.len else { return false; }
    var child = db.nodes[mod_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.FnDecl {
            let name = trim_ascii_ws(text_of(db, db.nodes[child].span));
            if fn_matches_config(cfg, name) {
                return true;
            }
        }
        child = db.nodes[child].next;
    }
    return false;
}

fn process_fn_decl(db: CompilerDb&, fn_id: i32, emit_fn: bool) {
    var active: i32[>..]  = [];
    var marks:  i32[>..<] = [];
    var sc = ScopeCtx { active: active, marks: marks, depth: 0 };
    scope_enter(sc);
    register_generic_params_in_scope(db, sc, fn_id);
    let p_start, p_count, body_id = register_fn_params(db, sc, fn_id);
    if body_id >= 0 && body_id < db.nodes.len {
        resolve_body_subtree(db, sc, body_id);
    }
    scope_leave(sc);
    if emit_fn {
        let el = if db.nodes[fn_id].end_line > 0 {
            db.nodes[fn_id].end_line
        } else {
            db.nodes[fn_id].const_val as i32
        };
        let ext_n = db.nodes[fn_id].ext_sym_node;
        let dep_n = db.nodes[fn_id].dep_msg_node;
        let ext_sp = if ext_n >= 0 && ext_n < db.nodes.len { db.nodes[ext_n].span } else { Span { .. } };
        let dep_sp = if dep_n >= 0 && dep_n < db.nodes.len { db.nodes[dep_n].span } else { Span { .. } };
        db.funcs.push(FunctionMeta {
            fn_sym:       db.nodes[fn_id].ref_sym,
            ret_span:     db.nodes[fn_id].aux_span,
            param_start:  p_start,
            param_count:  p_count,
            gen_start:    db.nodes[fn_id].gen_start,
            gen_count:    db.nodes[fn_id].gen_count,
            ret_start:    db.nodes[fn_id].ret_start,
            ret_count:    db.nodes[fn_id].ret_count,
            mod_flags:    db.nodes[fn_id].mod_flags,
            end_line:     el,
            ext_sym_span: ext_sp,
            dep_msg_span: dep_sp,
            span:         db.nodes[fn_id].span,
        });
    }
}

fn process_file_functions(db: CompilerDb&, cfg: const Config&, file_id: i32, any_target: bool) {
    let mod_id = db.files[file_id].root_node;
    guard mod_id >= 0 && mod_id < db.nodes.len else { return; }
    let is_targ = if any_target { db.files[file_id].is_target } else { true };
    let explicit_filter = cfg_has_explicit_fn_filter(cfg);
    let has_match = file_has_matching_fn(db, cfg, mod_id);
    var child = db.nodes[mod_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.FnDecl {
            let fn_name = trim_ascii_ws(text_of(db, db.nodes[child].span));
            let emit = is_targ && (if explicit_filter || has_match { fn_matches_config(cfg, fn_name) } else { false });
            process_fn_decl(db, child, emit);
        }
        child = db.nodes[child].next;
    }
}

fn next_value_field(db: const CompilerDb&, f: i32) -> i32 {
    var cur = f;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.FieldDecl && (db.nodes[cur].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 {
            return cur;
        }
        cur = db.nodes[cur].next;
    }
    return -1;
}

// A positional literal (`Pair { x, true }`, goose_spec.md §4.2) gives the
// fields in declaration order, pad fields left out, and may leave out the
// trailing ones that have defaults: each value is named after its field, so
// that typing and emission see a named literal.
fn name_positional_fields(db: CompilerDb&, lit: i32) {
    let first_v = db.nodes[lit].first;
    guard first_v >= 0 && db.nodes[first_v].kind == AstKind.FieldDecl && db.nodes[first_v].span.len == 0 else { return; }
    let sym = find_symbol_in_file(db, db.nodes[lit].span.file_id, trim_ascii_ws(text_of(db, db.nodes[lit].span)));
    guard sym >= 0 && sym < db.symbols.len else { return; }
    guard db.symbols[sym].kind == SymKind.StructSym || db.symbols[sym].kind == SymKind.VariantSym else { return; }
    let decl = db.symbols[sym].decl_node;
    guard decl >= 0 && decl < db.nodes.len else { return; }
    var f = next_value_field(db, db.nodes[decl].first);
    var v = first_v;
    for step in db.nodes.len {
        guard v >= 0 && v < db.nodes.len && f >= 0 else { break; }
        if db.nodes[v].kind == AstKind.FieldDecl && db.nodes[v].span.len == 0 {
            db.nodes[v].span = db.nodes[f].span;
        }
        f = next_value_field(db, db.nodes[f].next);
        v = db.nodes[v].next;
    }
}

fn build_hir(db: CompilerDb&, cfg: Config&) -> bool {
    var any_target = false;
    for i in db.files.len {
        if db.files[i].is_target {
            any_target = true;
        }
    }
    for i in db.files.len {
        register_module_items(db, i as i32, any_target);
    }
    eval_pending_consts(db);
    for j in db.files.len {
        process_file_functions(db, cfg, j as i32, any_target);
    }
    for n in db.nodes.len {
        if db.nodes[n].kind == AstKind.StructLit { name_positional_fields(db, n as i32); }
    }
    return true;
}

fn build_hir(db: CompilerDb&) -> bool {
    var cfg = default_config();
    return build_hir(db, cfg);
}
