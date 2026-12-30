// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Counted loops (goose_spec.md §6.4): the `while` loops hiss writes as a
// `for` over their trips or as a recursion Lean proves terminating. A shape
// is taken only where its measure follows from the code: a counter stepped
// by one toward a bound the loop leaves alone. Every other loop is written
// as before.

import std;
import model.db;
import config.loader;
import sema.types;
import sema.aborts;

// Which way a counted loop's counter goes toward its bound.
const COUNT_UP:   u8 = 1;
const COUNT_DOWN: u8 = 2;

// What a `while` loop is written as.
const LOOP_AS_IS:   u8 = 0; // `while`, as before
const LOOP_RANGE:   u8 = 1; // a `for` over its trips: a counted range
const LOOP_RECURSE: u8 = 2; // a `let rec` with `termination_by` its trips

// A counted `while` loop (counted_while): its counter, an identifier of
// the condition; the comparison with its bound; the bound, or -1 where
// it is the literal `adj` (a `<=` or `>=` bound moved by one, so that the
// comparison is strict); with a condition `cmp && rest`, rest.
struct CountedLoop {
    shape: u8  = 0,
    dir:   u8  = 0,
    ctr:   i32 = -1,
    cmp:   i32 = -1,
    bound: i32 = -1,
    rest:  i32 = -1,
    adj:   i64 = 0,
}

// The value of an integer literal written in decimal, or a character, or
// the negation of one: what an inclusive bound or a guard compares with.
recursive fn literal_value(db: const CompilerDb&, node_id: i32) -> i64, bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return 0, false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.UnaryExpr && db.nodes[node_id].op_tok == TOK_MINUS {
        let v, ok = literal_value(db, db.nodes[node_id].first);
        return sub_i64(0, v), ok && v >= 0;
    }
    let t = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if k == AstKind.CharLit { return decode_char_literal_value(t), true; }
    guard k == AstKind.IntLit && t.len > 0 && t.len <= 18 else { return 0, false; }
    var v: i64 = 0;
    for b in t {
        guard b >= '0' && b <= '9' else { return 0, false; }
        v = v * 10 + (b - '0');
    }
    return v, true;
}

// A character literal's code: only plain ASCII characters are taken.
fn decode_char_literal_value(t: const u8[:]) -> i64 {
    guard t.len == 3 && t[0] == '\'' && t[2] == '\'' && t[1] != '\\' && t[1] < 128 else { return -1; }
    return t[1];
}

// The least and greatest values of an integer type, as far as an i64
// holds them (a u64's greatest is cut to i64's).
fn int_ty_range(k: TyKind) -> i64, i64 {
    let w = int_width(k);
    if is_signed_ty(k) {
        if w >= 64 { return -9223372036854775807 - 1, 9223372036854775807; }
        let half = shl_i64(1, sub_i64(w, 1));
        return sub_i64(0, half), sub_i64(half, 1);
    }
    if w >= 63 { return 0, 9223372036854775807; }
    return 0, sub_i64(shl_i64(1, w), 1);
}

fn shl_i64(a: i64, n: i64) -> i64 {
    var v = a;
    for step in n { v = v * 2; }
    return v;
}

// Whether `node_id` names the variable `name`, at its own type (not
// widened to the type of the other operand, which would compare the
// counter after a wrap it does not make at its own type).
fn is_plain_ident(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && db.nodes[node_id].kind == AstKind.Ident else { return false; }
    let c = db.nodes[node_id].coerce_ty;
    guard c == TyKind.Unknown || c == db.nodes[node_id].ty_kind else { return false; }
    return name.len == 0 || trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name;
}

// Whether an assignment's targets include the variable `name` (as the
// whole variable or a part of it).
fn assigns_root(db: const CompilerDb&, stmt_id: i32, name: const u8[:]) -> bool {
    let lhs = text_of(db, db.nodes[stmt_id].span);
    var at: i64 = 0;
    for step in inc_i64(lhs.len) {
        guard at <= lhs.len else { break; }
        let root, _, next = next_assign_target(lhs, at);
        if root == name { return true; }
        at = next;
    }
    return false;
}

recursive fn subtree_assigns_root(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if db.nodes[node_id].kind == AstKind.AssignStmt && assigns_root(db, node_id, name) { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_assigns_root(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

fn is_unit_lit(db: const CompilerDb&, node_id: i32) -> bool {
    let v, ok = literal_value(db, node_id);
    return ok && v == 1 && db.nodes[node_id].kind == AstKind.IntLit;
}

// Whether a statement steps the variable `name` by one in the direction
// `dir`: `i += 1`, `i++`, `i = i + 1` (or down, with `-`).
fn is_unit_step(db: const CompilerDb&, stmt_id: i32, name: const u8[:], dir: u8) -> bool {
    guard (db.nodes[stmt_id].flags & ASSIGN_FLAG_MULTI) == 0 else { return false; }
    guard trim_ascii_ws(text_of(db, db.nodes[stmt_id].span)) == name else { return false; }
    let op = db.nodes[stmt_id].op_tok;
    let rhs = db.nodes[stmt_id].first;
    if op == (if dir == COUNT_UP { TOK_INC } else { TOK_DEC }) { return rhs < 0; }
    if op == (if dir == COUNT_UP { TOK_PLUSEQ } else { TOK_MINUSEQ }) { return is_unit_lit(db, rhs); }
    guard op == TOK_ASSIGN && rhs >= 0 && db.nodes[rhs].kind == AstKind.BinaryExpr else { return false; }
    guard db.nodes[rhs].op_tok == (if dir == COUNT_UP { TOK_PLUS } else { TOK_MINUS }) else { return false; }
    let l = db.nodes[rhs].first;
    return l >= 0 && is_plain_ident(db, l, name) && is_unit_lit(db, db.nodes[l].next);
}

fn is_loop_kind(k: AstKind) -> bool {
    return k == AstKind.WhileStmt || k == AstKind.ForStmt || k == AstKind.LoopStmt;
}

// Whether a subtree breaks out of or continues the loop it is in: a
// `break` or `continue` not inside a loop of its own.
recursive fn has_loop_jump(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.BreakStmt || k == AstKind.ContinueStmt { return true; }
    guard !is_loop_kind(k) else { return false; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if has_loop_jump(db, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

recursive fn subtree_has_kind(db: const CompilerDb&, node_id: i32, kind: AstKind) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if db.nodes[node_id].kind == kind { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_has_kind(db, child, kind) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// The steps a counter takes along the paths through a statement, `n`
// taken before it: `ok` false where a path writes the counter otherwise
// than by one step in `dir`, steps it twice, or reaches a `continue` of
// the loop with other than one step; `falls` whether a path reaches the
// statement's end, with the steps it then has. A `break` or `return`
// leaves the loop: its paths may take any.
recursive fn walk_steps(
    db:   const CompilerDb&,
    node: i32,
    name: const u8[:],
    dir:  u8,
    n:    i32,
) -> bool, bool, i32 {
    guard node >= 0 && node < db.nodes.len else { return true, true, n; }
    let k = db.nodes[node].kind;
    if k == AstKind.Block || k == AstKind.BlockExpr { return walk_steps_block(db, node, name, dir, n); }
    if k == AstKind.AssignStmt && assigns_root(db, node, name) {
        guard n == 0 && is_unit_step(db, node, name, dir) else { return false, false, n; }
        return true, true, 1;
    }
    if k == AstKind.ContinueStmt { return n == 1, false, n; }
    if k == AstKind.BreakStmt || k == AstKind.ReturnStmt { return true, false, n; }
    if k == AstKind.IfStmt { return walk_steps_if(db, node, name, dir, n); }
    if k == AstKind.GuardStmt {
        // `guard c; ...` and `guard c else { s } ...` are `if c { ... }
        // else { s }` (§6.4): without an else, or one that reaches its end,
        // the rest of the block is skipped. hiss writes the rest after the
        // guard, which runs it anyway, so such a guard is not taken.
        let cond_n = db.nodes[node].first;
        let else_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        guard !subtree_assigns_root(db, cond_n, name) && !block_may_fall(db, else_n) else { return false, false, n; }
        let eok, _, _ = walk_steps(db, else_n, name, dir, n);
        return eok, true, n;
    }
    // Any other statement: a nested loop, a `match`, a `let`, a call. It
    // may neither write the counter nor leave this loop but by `return`.
    guard k != AstKind.DeferStmt && !subtree_assigns_root(db, node, name) && !has_loop_jump(db, node) else {
        return false, false, n;
    }
    return true, true, n;
}

recursive fn walk_steps_block(
    db:   const CompilerDb&,
    blk:  i32,
    name: const u8[:],
    dir:  u8,
    n:    i32,
) -> bool, bool, i32 {
    var m = n;
    var cur = db.nodes[blk].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let ok, falls, m2 = walk_steps(db, cur, name, dir, m);
        guard ok else { return false, false, m; }
        guard falls else { return true, false, m2; }
        m = m2;
        cur = db.nodes[cur].next;
    }
    return true, true, m;
}

recursive fn walk_steps_if(
    db:   const CompilerDb&,
    node: i32,
    name: const u8[:],
    dir:  u8,
    n:    i32,
) -> bool, bool, i32 {
    let cond_n = db.nodes[node].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    guard !subtree_assigns_root(db, cond_n, name) else { return false, false, n; }
    let tok, tfalls, tn = walk_steps(db, then_n, name, dir, n);
    guard tok else { return false, false, n; }
    var eok = true;
    var efalls = true;
    var en = n;
    if else_n >= 0 { eok, efalls, en = walk_steps(db, else_n, name, dir, n); }
    guard eok else { return false, false, n; }
    if tfalls && efalls { return tn == en, true, tn; }
    if tfalls { return true, true, tn; }
    if efalls { return true, true, en; }
    return true, false, n;
}

// The comparison of a counter with its bound, the counter on the left
// (`left`) or the right: `i < n`, `n > i` (up), `i > n`, `n < i` (down),
// and their inclusive forms against a literal, which the bound moved by
// one makes strict where the counter's type keeps it from wrapping (`i <=
// 9` as `i < 10`, `i >= 0` as `i > -1`).
fn match_counter_cmp(db: const CompilerDb&, cmp: i32, left: bool) -> bool, CountedLoop {
    var cl = CountedLoop {};
    guard cmp >= 0 && db.nodes[cmp].kind == AstKind.BinaryExpr else { return false, cl; }
    let op = db.nodes[cmp].op_tok;
    guard op == TOK_LT || op == TOK_LE || op == TOK_GT || op == TOK_GE else { return false, cl; }
    let l = db.nodes[cmp].first;
    let r = if l >= 0 { db.nodes[l].next } else { -1 };
    guard l >= 0 && r >= 0 else { return false, cl; }
    cl.ctr = if left { l } else { r };
    cl.bound = if left { r } else { l };
    guard is_plain_ident(db, cl.ctr, "") && is_int_ty(db.nodes[cl.ctr].ty_kind) else { return false, cl; }
    cl.cmp = cmp;
    let less = op == TOK_LT || op == TOK_LE;
    cl.dir = if less == left { COUNT_UP } else { COUNT_DOWN };
    if op == TOK_LT || op == TOK_GT { return true, cl; }
    let v, ok = literal_value(db, cl.bound);
    guard ok else { return false, cl; }
    let lo, hi = int_ty_range(db.nodes[cl.ctr].ty_kind);
    if cl.dir == COUNT_UP {
        guard v < hi && v >= lo else { return false, cl; }
        cl.adj = add_i64(v, 1);
    } else {
        guard v > lo && v <= hi else { return false, cl; }
        cl.adj = sub_i64(v, 1);
    }
    cl.bound = -1;
    return true, cl;
}

// Whether a bound reads the same value in every iteration: it calls
// nothing, cannot abort, and reads nothing the loop writes (through a
// field, a buffer method, a mutable reference argument or a view too).
fn bound_is_fixed(db: const CompilerDb&, st: const AnalysisState&, bound: i32, loop_n: i32) -> bool {
    guard bound >= 0 else { return true; }
    guard !subtree_has_kind(db, bound, AstKind.CallExpr) && !subtree_has_kind(db, bound, AstKind.UfcsCallExpr) else { return false; }
    guard !subtree_has_kind(db, bound, AstKind.IndexExpr) && !subtree_has_kind(db, bound, AstKind.SliceExpr) else { return false; }
    guard !node_may_abort(db, st, bound) else { return false; }
    return !operand_read_before_write(db, st, bound, loop_n, false);
}

// Whether the loop steps the counter of `cl` once toward its fixed bound
// on every path round it, and writes it no other way.
fn counter_steps(db: const CompilerDb&, st: const AnalysisState&, loop_n: i32, body_n: i32, rest: i32, cl: const CountedLoop) -> bool {
    let name = trim_ascii_ws(text_of(db, db.nodes[cl.ctr].span));
    guard !subtree_declares_name(db, body_n, name) else { return false; }
    guard !subtree_writes_root(db, st, loop_n, name, WRITES_NO_ASSIGN) else { return false; }
    guard rest < 0 || !subtree_assigns_root(db, rest, name) else { return false; }
    guard bound_is_fixed(db, st, cl.bound, loop_n) else { return false; }
    let wok, falls, n = walk_steps(db, body_n, name, cl.dir, 0);
    return wok && (!falls || n == 1);
}

// Whether a block reaches its end: its last statement is not a `return`,
// `break` or `continue`.
fn block_may_fall(db: const CompilerDb&, blk: i32) -> bool {
    guard blk >= 0 && blk < db.nodes.len else { return true; }
    let last = if db.nodes[blk].kind == AstKind.Block { db.nodes[blk].last } else { blk };
    guard last >= 0 else { return true; }
    let k = db.nodes[last].kind;
    return k != AstKind.ReturnStmt && k != AstKind.BreakStmt && k != AstKind.ContinueStmt;
}

// Whether each step of the counter `name` in a loop's body is a statement
// of the body itself, or within branches that each end by leaving the
// iteration. A branch that reaches its end joins the others after its
// `if`, and Lean's `do` passes the variables it wrote to that join as
// parameters: the termination proof of the call after it would no longer
// see the step.
recursive fn steps_unjoined(db: const CompilerDb&, node_id: i32, body_n: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return true; }
    if db.nodes[node_id].kind == AstKind.AssignStmt && assigns_root(db, node_id, name) {
        var c = node_id;
        for step in db.nodes.len {
            let p = db.nodes[c].parent;
            guard p >= 0 && p < db.nodes.len && p != body_n else { break; }
            if db.nodes[p].kind == AstKind.Block && block_may_fall(db, p) { return false; }
            c = p;
        }
        return true;
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if !steps_unjoined(db, child, body_n, name) { return false; }
        child = db.nodes[child].next;
    }
    return true;
}

// A `while` loop that counts: its condition starts with the comparison
// of a counter with a fixed bound, and every path through its body that
// goes round again steps the counter once toward the bound. Such a loop
// stops within `Hiss.trips` iterations of where it starts. Written as a
// `for` over its trips (LOOP_RANGE) where it is exactly a counted range:
// the comparison is the whole condition and the body neither breaks,
// continues nor returns; else as a recursion whose termination Lean
// checks (LOOP_RECURSE), where `allow_rec` and each step is outside the
// branches Lean's `do` joins after their `if` (steps_unjoined).
fn counted_while(db: const CompilerDb&, st: const AnalysisState&, loop_n: i32, allow_rec: bool) -> CountedLoop {
    var none = CountedLoop {};
    let cond_n = db.nodes[loop_n].first;
    let body_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    guard cond_n >= 0 && body_n >= 0 else { return none; }
    var cmp = cond_n;
    var rest: i32 = -1;
    if db.nodes[cond_n].kind == AstKind.BinaryExpr && db.nodes[cond_n].op_tok == TOK_ANDAND {
        cmp = db.nodes[cond_n].first;
        rest = if cmp >= 0 { db.nodes[cmp].next } else { -1 };
    }
    // The counter is the side the loop steps: try the left, then the right.
    var cl = CountedLoop {};
    var found = false;
    for side in 2 {
        let ok, c = match_counter_cmp(db, cmp, side == 0);
        if ok && counter_steps(db, st, loop_n, body_n, rest, c) {
            cl = c;
            found = true;
            break;
        }
    }
    guard found else { return none; }
    cl.rest = rest;
    guard !subtree_has_kind(db, body_n, AstKind.DeferStmt) else { return none; }
    let exits = has_loop_jump(db, body_n) || subtree_has_kind(db, body_n, AstKind.ReturnStmt);
    if rest < 0 && !exits {
        cl.shape = LOOP_RANGE;
        return cl;
    }
    guard allow_rec && steps_unjoined(db, body_n, body_n, trim_ascii_ws(text_of(db, db.nodes[cl.ctr].span))) else { return none; }
    cl.shape = LOOP_RECURSE;
    return cl;
}

// Whether the function declares `name` outside the subtree `skip`: a
// parameter, or a `let`, `var`, loop or match binder elsewhere in it.
recursive fn declares_outside(db: const CompilerDb&, node_id: i32, skip: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && node_id != skip else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.ParamDecl { return trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name; }
    if node_declares_name(db, node_id, name) { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if declares_outside(db, child, skip, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// The variables a loop written as a recursion takes and gives back: those
// it writes (collect_written_names) that are declared outside it. false
// where one it writes is declared both inside and out, or nowhere in the
// function.
fn loop_state_vars(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    fn_node: i32,
    loop_n:  i32,
    out:     u8[..64][>..]&,
) -> bool {
    out.clear();
    var names: u8[..64][>..] = [];
    collect_written_names(db, st, loop_n, names);
    for nm in names {
        let inner = subtree_declares_name(db, loop_n, nm[..]);
        let outer = declares_outside(db, fn_node, loop_n, nm[..]);
        if inner {
            guard !outer else { return false; }
            continue;
        }
        guard outer else { return false; }
        out.push(nm);
    }
    return out.len > 0;
}
