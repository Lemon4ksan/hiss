// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Counted loops and decreasing recursion (goose_spec.md §6.4, §7.8): the
// `while` loops hiss writes as a `for` over their trips or as a recursion
// Lean proves terminating, and the recursive functions it writes with
// `termination_by`. A shape is taken only where its measure follows from
// the code: a counter stepped by one toward a bound the loop leaves alone,
// an argument counted down under a guard. Every other loop and recursion
// is written as before.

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

// What a recursive function's termination rests on (fn_rec_measure).
const REC_PARTIAL: u8 = 0; // nothing hiss sees: `partial def`, as before
const REC_PLAIN:   u8 = 1; // no call back into itself: a plain `def`
const REC_DOWN:    u8 = 2; // an argument counted down by one above `lit`
const REC_UP:      u8 = 3; // an argument counted up by one below `lit`
const REC_ZERO:    u8 = 4; // an argument counted down by one, not at zero
const REC_REM:     u8 = 5; // an argument replaced by a remainder by it

struct RecMeasure {
    kind:  u8  = 0,
    param: i32 = -1,
    lit:   i64 = 0,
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

// --- Recursion --------------------------------------------------------

// Whether the function at `idx` is reached again from a function it calls
// other than itself: a cycle of several functions, which hiss writes as
// `partial def`s.
fn in_wider_cycle(st: const AnalysisState&, idx: i32) -> bool {
    var seen:  bool[>..] = [];
    var stack: i32[>..]  = [];
    for i in st.plans.len { seen.push(false); }
    let cs = st.plans[idx].callee_start;
    for k in st.plans[idx].callee_count {
        let t = st.callees[add_i32(cs, k)];
        if t >= 0 && t < st.plans.len && t != idx && !seen[t] { seen[t] = true; stack.push(t); }
    }
    for step in add_i64(st.plans.len, 1) {
        guard stack.len > 0 else { break; }
        let cur = stack[dec_i64(stack.len)];
        let _ = stack.pop();
        let c0 = st.plans[cur].callee_start;
        for k in st.plans[cur].callee_count {
            let t = st.callees[add_i32(c0, k)];
            if t == idx { return true; }
            if t >= 0 && t < st.plans.len && !seen[t] { seen[t] = true; stack.push(t); }
        }
    }
    return false;
}

recursive fn collect_self_calls(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, idx: i32, out: i32[>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && find_plan_by_node(db, st, node_id) == idx {
        out.push(node_id);
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_self_calls(db, st, child, idx, out);
        child = db.nodes[child].next;
    }
}

// What a guard says of the parameter `name`: a bound below it (`lo <
// name`), above it (`name < hi`), or that it is not zero. A fact is the
// comparison of the parameter with a literal, its negation, or one of the
// conjuncts of an `&&` that holds (of a `||` that does not).
struct GuardFacts {
    has_lo:  bool = false,
    lo:      i64  = 0,
    has_hi:  bool = false,
    hi:      i64  = 0,
    nonzero: bool = false,
}

fn add_lo(f: GuardFacts&, v: i64) {
    if !f.has_lo || v > f.lo { f.lo = v; }
    f.has_lo = true;
}

fn add_hi(f: GuardFacts&, v: i64) {
    if !f.has_hi || v < f.hi { f.hi = v; }
    f.has_hi = true;
}

// A comparison with its operands swapped: `a < b` as `b > a`.
fn flip_cmp(op: u8) -> u8 {
    if op == TOK_LT { return TOK_GT; }
    if op == TOK_GT { return TOK_LT; }
    if op == TOK_LE { return TOK_GE; }
    if op == TOK_GE { return TOK_LE; }
    return op;
}

// The comparison that holds where `op` does not: `a < b` as `a >= b`.
fn negate_cmp(op: u8) -> u8 {
    if op == TOK_LT { return TOK_GE; }
    if op == TOK_GE { return TOK_LT; }
    if op == TOK_GT { return TOK_LE; }
    if op == TOK_LE { return TOK_GT; }
    if op == TOK_EQ { return TOK_NE; }
    if op == TOK_NE { return TOK_EQ; }
    return op;
}

// One comparison of the parameter with a literal, `holds` or not: read as
// `name OP v`, a bound below it, above it, or that it is not zero.
fn add_cmp_fact(db: const CompilerDb&, cmp: i32, holds: bool, name: const u8[:], ty: TyKind, f: GuardFacts&) {
    let l = db.nodes[cmp].first;
    let r = if l >= 0 { db.nodes[l].next } else { -1 };
    guard l >= 0 && r >= 0 else { return; }
    let left = is_plain_ident(db, l, name);
    guard left || is_plain_ident(db, r, name) else { return; }
    let v, ok = literal_value(db, if left { r } else { l });
    guard ok else { return; }
    let lo_t, hi_t = int_ty_range(ty);
    guard v >= lo_t && v <= hi_t else { return; }
    let op0 = if left { db.nodes[cmp].op_tok } else { flip_cmp(db.nodes[cmp].op_tok) };
    let op = if holds { op0 } else { negate_cmp(op0) };
    if op == TOK_GT { add_lo(f, v); }
    if op == TOK_GE && v > lo_t { add_lo(f, sub_i64(v, 1)); }
    if op == TOK_LT { add_hi(f, v); }
    if op == TOK_LE && v < hi_t { add_hi(f, add_i64(v, 1)); }
    if op == TOK_NE && v == 0 { f.nonzero = true; }
}

recursive fn add_cond_facts(db: const CompilerDb&, cond: i32, holds: bool, name: const u8[:], ty: TyKind, f: GuardFacts&) {
    guard cond >= 0 && cond < db.nodes.len else { return; }
    let k = db.nodes[cond].kind;
    let op = db.nodes[cond].op_tok;
    if k == AstKind.UnaryExpr && op == TOK_BANG {
        add_cond_facts(db, db.nodes[cond].first, !holds, name, ty, f);
        return;
    }
    guard k == AstKind.BinaryExpr else { return; }
    if (op == TOK_ANDAND && holds) || (op == TOK_OROR && !holds) {
        let a = db.nodes[cond].first;
        add_cond_facts(db, a, holds, name, ty, f);
        if a >= 0 { add_cond_facts(db, db.nodes[a].next, holds, name, ty, f); }
        return;
    }
    if op == TOK_LT || op == TOK_LE || op == TOK_GT || op == TOK_GE || op == TOK_EQ || op == TOK_NE {
        add_cmp_fact(db, cond, holds, name, ty, f);
    }
}

// Whether hiss writes a condition as it is, as the `if` Lean's
// termination proof reads: it calls nothing and cannot abort.
fn plain_cond(db: const CompilerDb&, st: const AnalysisState&, cond: i32) -> bool {
    guard cond >= 0 && !node_may_abort(db, st, cond) else { return false; }
    return !subtree_has_kind(db, cond, AstKind.CallExpr) && !subtree_has_kind(db, cond, AstKind.UfcsCallExpr);
}

// The guards of the statements before `c` in its block: a `guard`'s
// condition, where its else leaves (hiss writes the statements after any
// other guard to run whether it holds or not), and the negation of an
// `if`'s whose only branch returns.
fn add_earlier_facts(db: const CompilerDb&, st: const AnalysisState&, c: i32, name: const u8[:], ty: TyKind, f: GuardFacts&) {
    var s = db.nodes[c].prev;
    for back in db.nodes.len {
        guard s >= 0 && s < db.nodes.len else { break; }
        let sc = db.nodes[s].first;
        let k = db.nodes[s].kind;
        let leaves = sc >= 0 && !block_may_fall(db, db.nodes[sc].next);
        if k == AstKind.GuardStmt && leaves && plain_cond(db, st, sc) { add_cond_facts(db, sc, true, name, ty, f); }
        if k == AstKind.IfStmt && plain_cond(db, st, sc) {
            let tb = db.nodes[sc].next;
            if tb >= 0 && db.nodes[tb].next < 0 && block_returns(db, tb) { add_cond_facts(db, sc, false, name, ty, f); }
        }
        s = db.nodes[s].prev;
    }
}

// The guards a call is under, from its statement up to the function's
// body: the conditions of the `if`s it is in a branch of, and in each
// block, those of the `guard`s before it and of the `if`s before it that
// return (add_earlier_facts). Each is a plain condition, which hiss writes
// as the `if` Lean's termination proof reads.
fn call_guard_facts(
    db:     const CompilerDb&,
    st:     const AnalysisState&,
    call_n: i32,
    body_n: i32,
    name:   const u8[:],
    ty:     TyKind,
) -> GuardFacts {
    var f = GuardFacts {};
    var c = call_n;
    for step in db.nodes.len {
        let p = db.nodes[c].parent;
        guard p >= 0 && p < db.nodes.len else { break; }
        if db.nodes[p].kind == AstKind.IfStmt {
            let cond_n = db.nodes[p].first;
            let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
            let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
            if (c == then_n || c == else_n) && plain_cond(db, st, cond_n) {
                add_cond_facts(db, cond_n, c == then_n, name, ty, f);
            }
        }
        if db.nodes[p].kind == AstKind.Block { add_earlier_facts(db, st, c, name, ty, f); }
        if p == body_n { break; }
        c = p;
    }
    return f;
}

// The argument a call passes at the `pos`-th parameter, or -1.
fn call_arg_at(db: const CompilerDb&, call_n: i32, pos: i32) -> i32 {
    var a = db.nodes[call_n].first;
    for i in pos {
        guard a >= 0 else { return -1; }
        a = db.nodes[a].next;
    }
    return a;
}

fn count_children(db: const CompilerDb&, node_id: i32) -> i32 {
    var n: i32 = 0;
    var c = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        n = inc_i32(n);
        c = db.nodes[c].next;
    }
    return n;
}

// How an argument moves the parameter `name`: `name - 1` (-1), `name + 1`
// (1), `x % name` (2, a remainder by it), anything else (0).
fn arg_step(db: const CompilerDb&, arg: i32, name: const u8[:]) -> i32 {
    guard arg >= 0 && db.nodes[arg].kind == AstKind.BinaryExpr else { return 0; }
    let op = db.nodes[arg].op_tok;
    let l = db.nodes[arg].first;
    let r = if l >= 0 { db.nodes[l].next } else { -1 };
    guard l >= 0 && r >= 0 else { return 0; }
    if op == TOK_MOD { return if is_plain_ident(db, r, name) && is_plain_ident(db, l, "") { 2 } else { 0 }; }
    guard is_plain_ident(db, l, name) && is_unit_lit(db, r) else { return 0; }
    if op == TOK_MINUS { return -1; }
    if op == TOK_PLUS { return 1; }
    return 0;
}

// The measure the calls at `calls` give the parameter `param` (the
// `pos`-th): each counts it down by one under a guard giving a bound below
// it (the least of them is the measure's), or one that it is not zero;
// each counts it up under a bound above it; or each passes a remainder by
// it.
fn param_measure(
    db:     const CompilerDb&,
    st:     const AnalysisState&,
    body_n: i32,
    param:  i32,
    pos:    i32,
    calls:  const i32[:],
) -> RecMeasure {
    var m = RecMeasure { kind: REC_PARTIAL, param: param };
    let name = trim_ascii_ws(text_of(db, db.nodes[param].span));
    let sp = db.nodes[param].aux_span;
    let td = parse_type_desc(db, text_of(db, sp), sp.file_id);
    let ty = td.kind;
    guard is_int_ty(ty) && !td.is_ref && !is_mut_ref_param(td) else { return m; }
    var step: i32 = 0;
    var all_lo = true;
    var all_hi = true;
    var all_nonzero = true;
    var lo: i64 = 0;
    var hi: i64 = 0;
    for ci in calls.len {
        let s = arg_step(db, call_arg_at(db, calls[ci], pos), name);
        guard s != 0 && (ci == 0 || s == step) else { return m; }
        step = s;
        if s == 2 { continue; }
        let f = call_guard_facts(db, st, calls[ci], body_n, name, ty);
        if !f.has_lo { all_lo = false; } else if ci == 0 || f.lo < lo { lo = f.lo; }
        if !f.has_hi { all_hi = false; } else if ci == 0 || f.hi > hi { hi = f.hi; }
        if !(f.nonzero || (f.has_lo && f.lo >= 0)) { all_nonzero = false; }
    }
    if step == 2 { m.kind = REC_REM; return m; }
    if step == 1 && all_hi { m.kind = REC_UP; m.lit = hi; return m; }
    if step == -1 && all_lo { m.kind = REC_DOWN; m.lit = lo; return m; }
    if step == -1 && all_nonzero { m.kind = REC_ZERO; return m; }
    return m;
}

// What the recursive function at `idx` terminates by (goose_spec.md
// §7.8): no call back into itself (REC_PLAIN); or one parameter that is
// neither written nor declared again in its body, which every call back
// into it moves toward a bound by one under a guard, or replaces by a
// remainder by it. A function of a wider cycle stays REC_PARTIAL.
fn fn_rec_measure(db: const CompilerDb&, st: const AnalysisState&, idx: i32) -> RecMeasure {
    var m = RecMeasure {};
    guard idx >= 0 && idx < st.plans.len && !in_wider_cycle(st, idx) else { return m; }
    let fn_node = st.plans[idx].fn_node;
    let body_n = st.plans[idx].body_node;
    guard body_n >= 0 else { return m; }
    var calls: i32[>..] = [];
    collect_self_calls(db, st, body_n, idx, calls);
    if calls.len == 0 {
        m.kind = REC_PLAIN;
        return m;
    }
    var nparams: i32 = 0;
    var c = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        if db.nodes[c].kind == AstKind.ParamDecl { nparams = inc_i32(nparams); }
        c = db.nodes[c].next;
    }
    for ci in calls.len {
        guard db.nodes[calls[ci]].kind == AstKind.CallExpr && count_children(db, calls[ci]) == nparams else { return m; }
    }
    var written: u8[..64][>..] = [];
    collect_written_names(db, st, body_n, written);
    var pos: i32 = 0;
    var p = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { break; }
        if db.nodes[p].kind == AstKind.ParamDecl {
            let name = trim_ascii_ws(text_of(db, db.nodes[p].span));
            if !str_in_list(written, name) && !subtree_declares_name(db, body_n, name) {
                let pm = param_measure(db, st, body_n, p, pos, calls[..]);
                if pm.kind != REC_PARTIAL { return pm; }
            }
            pos = inc_i32(pos);
        }
        p = db.nodes[p].next;
    }
    return m;
}
