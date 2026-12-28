// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Core AST, HIR, and Spec-IR fixed-size arena structures and index-tree helpers.

import std;
import dictionary;

let TOK_EOF:        u8 = 0;
let TOK_IDENT:      u8 = 1;
let TOK_NUMBER:     u8 = 2;
let TOK_STRING:     u8 = 3;
let TOK_CHAR:       u8 = 4;
let TOK_FLOAT:      u8 = 5;
let TOK_RAW_STRING: u8 = 6;

let TOK_NAMESPACE: u8 = 10;
let TOK_IMPORT:    u8 = 11;
let TOK_FROM:      u8 = 12;
let TOK_CONST:     u8 = 13;
let TOK_LET:       u8 = 14;
let TOK_VAR:       u8 = 15;
let TOK_FN:        u8 = 16;
let TOK_INLINE:    u8 = 17;
let TOK_CHECKFREE: u8 = 18;
let TOK_RECURSIVE: u8 = 19;
let TOK_STRUCT:    u8 = 20;
let TOK_ROOT:      u8 = 21;
let TOK_ENUM:      u8 = 22;
let TOK_TYPE:      u8 = 23;
let TOK_GUARD:     u8 = 24;
let TOK_ELSE:      u8 = 25;
let TOK_DEFER:     u8 = 26;
let TOK_IF:        u8 = 27;
let TOK_MATCH:     u8 = 28;
let TOK_FOR:       u8 = 29;
let TOK_IN:        u8 = 30;
let TOK_WHILE:     u8 = 31;
let TOK_LOOP:      u8 = 32;
let TOK_RETURN:    u8 = 33;
let TOK_BREAK:     u8 = 34;
let TOK_CONTINUE:  u8 = 35;
let TOK_AS:        u8 = 36;
let TOK_TRUE:      u8 = 37;
let TOK_FALSE:     u8 = 38;
let TOK_EXTERN:    u8 = 39;
let TOK_EXPORT:    u8 = 40;

let TOK_LPAREN:     u8 = 41;
let TOK_RPAREN:     u8 = 42;
let TOK_LBRACKET:   u8 = 43;
let TOK_RBRACKET:   u8 = 44;
let TOK_LCURLY:     u8 = 45;
let TOK_RCURLY:     u8 = 46;
let TOK_SEMI:       u8 = 47;
let TOK_COMMA:      u8 = 48;
let TOK_COLON:      u8 = 49;
let TOK_COLONCOLON: u8 = 50;
let TOK_DOT:        u8 = 51;
let TOK_DOTDOT:     u8 = 52;
let TOK_GROW:       u8 = 53;
let TOK_GROWSHRINK: u8 = 54;
let TOK_ARROW:      u8 = 55;
let TOK_FATARROW:   u8 = 56;

let TOK_AS_BANG:    u8 = 60;
let TOK_REBIND:     u8 = 61;
let TOK_REF_EQ:     u8 = 62;
let TOK_REF_NE:     u8 = 63;
let TOK_SHL:        u8 = 65;
let TOK_SHR:        u8 = 66;
let TOK_LE:         u8 = 67;
let TOK_GE:         u8 = 68;
let TOK_EQ:         u8 = 69;
let TOK_NE:         u8 = 70;
let TOK_ANDAND:     u8 = 71;
let TOK_OROR:       u8 = 72;
let TOK_LT:         u8 = 73;
let TOK_GT:         u8 = 74;
let TOK_ASSIGN:     u8 = 75;
let TOK_PLUSEQ:     u8 = 76;
let TOK_MINUSEQ:    u8 = 77;
let TOK_MULEQ:      u8 = 78;
let TOK_DIVEQ:      u8 = 79;
let TOK_MODEQ:      u8 = 80;
let TOK_OREQ:       u8 = 81;
let TOK_ANDEQ:      u8 = 82;
let TOK_XOREQ:      u8 = 83;
let TOK_SHLEQ:      u8 = 84;
let TOK_SHREQ:      u8 = 85;
let TOK_INC:        u8 = 86;
let TOK_DEC:        u8 = 87;
let TOK_PLUS:       u8 = 88;
let TOK_MINUS:      u8 = 89;
let TOK_MUL:        u8 = 90;
let TOK_DIV:        u8 = 91;
let TOK_MOD:        u8 = 92;
let TOK_AMP:        u8 = 93;
let TOK_PIPE:       u8 = 94;
let TOK_CARET:      u8 = 95;
let TOK_BANG:       u8 = 96;
let TOK_TILDE:      u8 = 97;
let TOK_QUESTION:   u8 = 98;
let TOK_OTHER:      u8 = 99;
let TOK_SIMD:       u8 = 100;
let TOK_DEPRECATED: u8 = 101;
let TOK_TRUSTED:    u8 = 102;
let TOK_CORO:       u8 = 103;
let TOK_THREAD_FN:  u8 = 104;
let TOK_LINEAR:     u8 = 105;
let TOK_REUSABLE:   u8 = 106;
let TOK_BLOCK:      u8 = 107;
let TOK_NULL:       u8 = 108;
let TOK_SELF:       u8 = 109;
let TOK_YIELD:      u8 = 110;
let TOK_RESUME:     u8 = 111;

enum VisitState {
    Unvisited,
    Active,
    Done,
}

struct Span {
    file_id: i32 = 0,
    at:      i32 = 0,
    len:     i32 = 0,
    line:    i32 = 0,
    col:     i32 = 0,
}

struct SourceFile {
    path_span:     Span,
    disk_span:     Span,
    pkg_root_span: Span,
    ns_span:       Span,
    text_start:    i32        = 0,
    text_len:      i32        = 0,
    tok_start:     i32        = 0,
    tok_count:     i32        = 0,
    root_node:     i32        = -1,
    is_target:     bool       = false,
    is_umbrella:   bool       = false,
    visit_state:   VisitState = VisitState.Unvisited,
}

struct Token {
    kind: u8 = 0,
    span: Span,
}

enum AstKind {
    Module,
    Namespace,
    Import,
    ConstDecl,
    LetDecl,
    EnumDecl,
    StructDecl,
    FieldDecl,
    FnDecl,
    ParamDecl,
    Block,
    GuardStmt,
    DeferStmt,
    IfStmt,
    MatchStmt,
    MatchArm,
    ForStmt,
    WhileStmt,
    ReturnStmt,
    AssignStmt,
    BinaryExpr,
    UnaryExpr,
    CastExpr,
    CallExpr,
    UfcsCallExpr,
    FieldExpr,
    IndexExpr,
    SliceExpr,
    StructLit,
    Ident,
    IntLit,
    CharLit,
    BoolLit,
    IfExpr,
    LoopStmt,
    BreakStmt,
    ContinueStmt,
    ArrayLit,
    UnresolvedHazard,
    StringLit,
    FloatLit,
    NullLit,
    SelfExpr,
    BlockExpr,
    TypeList,
    TypeRef,
    GenericParam,
    GenericArg,
    PatVariant,
    PatRange,
    PatOr,
    PatWild,
    TrailingBlock,
    TypeAlias,
    ExternBlock,
    YieldExpr,
    ConstIf,
    ConstAssert,
    DiagNote,
}

enum ValType {
    Unknown,
    Bool,
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
    F32,
    F64,
    SliceU8,
    FixedArray,
    BoundedVec,
    GrowVec,
    StructVal,
    EnumVal,
    RefParam,
}

enum TyKind {
    Unknown,
    Void,
    Bool,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    IntLit,
    Struct,
    Enum,
    ByteSlice,
    ByteBuf,
    Slice,
    Unsupported,
    F32,
    F64,
    Varint,
    Optional,
    RelRef,
    FnType,
    GenericParam,
    FixedArray,
    BoundedVec,
    GrowVec,
    GrowShrinkVec,
    Variant,
    IndexType,
}

enum ArrayKind {
    None,
    Fixed,
    Var,
    Varint,
    Bounded,
    StaticCap,
    Grow,
    GrowShrink,
    Slice,
}

struct ArrayTypeInfo {
    kind:      ArrayKind = ArrayKind.None,
    is_const:  bool      = false,
    is_ref:    bool      = false,
    elem_span: Span,
    dim_span:  Span,
}

enum CastMode {
    None,
    CheckedAs,
    TruncateAsBang,
}

const FN_FLAG_RECURSIVE:      u8  = 1;
const FN_FLAG_GENERIC:        u8  = 2;
const FN_FLAG_EXTERN:         u8  = 4;
const FN_FLAG_GEN_BUF:        u8  = 8; // Deprecated; kept for backward compat with sema/.
const FN_MOD_RECURSIVE:       u16 = 1;
const FN_MOD_GENERIC:         u16 = 2;
const FN_MOD_EXTERN:          u16 = 4;
const FN_MOD_INLINE:          u16 = 8;
const FN_MOD_CHECKFREE:       u16 = 16;
const FN_MOD_EXPORT:          u16 = 32;
const FN_MOD_SIMD:            u16 = 64;
const FN_MOD_DEPRECATED:      u16 = 128;
const FN_MOD_TRUSTED:         u16 = 256;
const FN_MOD_CORO:            u16 = 512;
const FN_MOD_THREAD_FN:       u16 = 1024;
const FN_MOD_NESTED:          u16 = 2048;
const FN_MOD_ROOT:            u16 = 4096;
const FN_MOD_PURE:            u16 = 8192; // `extern pure fn` (goose_spec.md §7.10)
const RET_FLAG_FROM:          u8  = 1;
const RET_FLAG_FROM_GLOBAL:   u8  = 2;
const FOR_FLAG_RANGE:         u8  = 1;
const FOR_FLAG_ELEM:          u8  = 2;
const FOR_FLAG_TWO_ARG:       u8  = 4;
const FOR_FLAG_CONST:         u8  = 8;
const FOR_FLAG_ELEM_IDX:      u8  = 16;
const FOR_FLAG_REF:           u8  = 32;
const FOR_FLAG_HAS_IDX:       u8  = 64;
const FOR_FLAG_TYPED:         u8  = 128;
const SLICE_FLAG_HAS_LO:      u8  = 1;
const SLICE_FLAG_HAS_HI:      u8  = 2;
const SLICE_FLAG_COLON:       u8  = 4;
const SLICE_FLAG_NEG_LO:      u8  = 8;
const SLICE_FLAG_NEG_HI:      u8  = 16;
const STRUCT_LIT_HAS_REST:    u8  = 1;
const STRUCT_FLAG_ROOT:       u8  = 1;
const ARRAY_LIT_FLAG_REPEAT:  u8  = 1;
const ARRAY_LIT_FLAG_SELF_TY: u8  = 8; // Typed by its elements: no destination names its type.
const MATCH_FLAG_EXPR:        u8  = 1;
const SYM_FLAG_CONST_REF:     u8  = 1;
const SYM_FLAG_MUT_REF:       u8  = 2;
const SYM_FLAG_IS_VAR:        u8  = 4;
const SYM_FLAG_CONST_DONE:    u8  = 8;  // classify_consts looked at the constant.
const SYM_FLAG_CONST_LEFT:    u8  = 16; // hiss does not declare it; const_problem says why.
const SYM_FLAG_CONST_LATE:    u8  = 32; // Declared after the module's types.
const ASSIGN_FLAG_FIELD:      u8  = 1;
const ASSIGN_FLAG_INDEX:      u8  = 2;
const ASSIGN_FLAG_IMMUT:      u8  = 4;
const ASSIGN_FLAG_MULTI:      u8  = 8;
const ASSIGN_FLAG_GLOBAL:     u8  = 16; // A target is a global variable (`counter += 1`, `gp.x = 3`).
const IDENT_FLAG_IMMUT:       u8  = 1;
const IDENT_FLAG_BUF:         u8  = 2;
const IDENT_FLAG_GLOBAL_QUAL: u8  = 4;
const LET_FLAG_MULTI:         u8  = 1;
const LET_FLAG_REUSABLE:      u8  = 2;
const LET_FLAG_NO_INIT:       u8  = 4;
const PARAM_FLAG_VAR:         u8  = 1;
const PARAM_FLAG_UNTYPED:     u8  = 2;
const PARAM_FLAG_HAS_DEFAULT: u8  = 4;
const PARAM_FLAG_LET_FIELD:   u8  = 8;
const PARAM_FLAG_CONST_FIELD: u8  = 16;
const PARAM_FLAG_PAD_FIELD:   u8  = 32;
const GEN_PARAM_FLAG_CONST:   u8  = 1;
const GEN_PARAM_FLAG_BOUND:   u8  = 2;
const PAT_FLAG_REF_BIND:      u8  = 1;
const PAT_FLAG_NEG_LO:        u8  = 2;
const PAT_FLAG_NEG_HI:        u8  = 4;

struct AstNode {
    kind:         AstKind   = AstKind.Ident,
    val_type:     ValType   = ValType.Unknown,
    ty_kind:      TyKind    = TyKind.Unknown,
    elem_ty:      TyKind    = TyKind.Unknown,
    coerce_ty:    TyKind    = TyKind.Unknown,
    cast_mode:    CastMode  = CastMode.None,
    array_kind:   ArrayKind = ArrayKind.None,
    op_tok:       u8        = 0,
    flags:        u8        = 0,
    extra_flags:  u8        = 0,
    mod_flags:    u16       = 0,
    parent:       i32       = -1,
    first:        i32       = -1,
    last:         i32       = -1,
    prev:         i32       = -1,
    next:         i32       = -1,
    ref_sym:      i32       = -1,
    ty_sym:       i32       = -1,
    arr_len:      i32       = -1,
    gen_start:    i32       = 0,
    gen_count:    i32       = 0,
    ret_start:    i32       = 0,
    ret_count:    i32       = 0,
    extra_start:  i32       = 0,
    extra_count:  i32       = 0,
    end_line:     i32       = 0,
    dep_msg_node: i32       = -1,
    ext_sym_node: i32       = -1,
    const_val:    u64       = 0,
    has_const:    bool      = false,
    decl_ns_span: Span,
    aux_span:     Span,
    span:         Span,
}

enum SymKind {
    ConstSym,
    FnSym,
    StructSym,
    EnumSym,
    ParamSym,
    LocalSym,
    TypeAliasSym,
    VariantSym,
    FieldSym,
    TypeParamSym,
}

struct Symbol {
    kind:            SymKind = SymKind.ConstSym,
    name_span:       Span,
    qual_span:       Span,
    type_span:       Span,
    decl_node:       i32        = -1,
    val_type:        ValType    = ValType.Unknown,
    ty_kind:         TyKind     = TyKind.Unknown,
    ty_sym:          i32        = -1,
    sym_flags:       u8         = 0,
    mod_flags:       u16        = 0,
    is_ref_mut:      bool       = false,
    is_var:          bool       = false,
    is_const_global: bool       = false,
    next_overload:   i32        = -1,
    scope_depth:     i32        = 0,
    root_param:      i32        = -1,
    const_val:       u64        = 0,
    has_const:       bool       = false,
    visit_state:     VisitState = VisitState.Unvisited,
    span:            Span,
}

struct FunctionMeta {
    fn_sym:       i32 = -1,
    ret_span:     Span,
    param_start:  i32 = 0,
    param_count:  i32 = 0,
    gen_start:    i32 = 0,
    gen_count:    i32 = 0,
    ret_start:    i32 = 0,
    ret_count:    i32 = 0,
    mod_flags:    u16 = 0,
    end_line:     i32 = 0,
    ext_sym_span: Span,
    dep_msg_span: Span,
    span:         Span,
}

struct CompilerDb {
    files:     SourceFile[>..]&,
    text:      u8[>..]&,
    tokens:    Token[>..]&,
    nodes:     AstNode[>..]&,
    symbols:   Symbol[>..]&,
    funcs:     FunctionMeta[>..]&,
    sym_index: dictionary<u64, i32>&,
    work:      i32[>..<]&,
}

fn fnv1a_hash(s: const u8[:]) -> u64 {
    return hash(s);
}

fn inc_i32(x: i32) -> i32 {
    return x + 1;
}

fn dec_i32(x: i32) -> i32 {
    return x - 1;
}

fn add_i32(a: i32, b: i32) -> i32 {
    return a + b;
}

fn sub_i32(a: i32, b: i32) -> i32 {
    return a - b;
}

fn inc_i64(x: i64) -> i64 {
    return x + 1;
}

fn dec_i64(x: i64) -> i64 {
    return x - 1;
}

fn add_i64(a: i64, b: i64) -> i64 {
    return a + b;
}

fn sub_i64(a: i64, b: i64) -> i64 {
    return a - b;
}

fn add_u64(a: u64, b: u64) -> u64 {
    return a + b;
}

fn sub_u64(a: u64, b: u64) -> u64 {
    return a - b;
}

fn mul_u64(a: u64, b: u64) -> u64 {
    return a * b;
}

fn shl_u64(a: u64, b: u64) -> u64 {
    return a << b;
}

fn put_text(db: CompilerDb&, s: const u8[:]) -> Span {
    let at_raw = db.text.len;
    guard at_raw <= 2147483647 && s.len <= 2147483647 - at_raw else {
        return Span { file_id: 0, at: 0, len: 0, line: 0, col: 0 };
    }
    let at = at_raw as i32;
    db.text.append(s);
    return Span { file_id: 0, at: at, len: s.len as i32, line: 0, col: 0 };
}

fn put_text_at(db: CompilerDb&, s: const u8[:], file_id: i32, line: i32, col: i32) -> Span {
    let at_raw = db.text.len;
    guard at_raw <= 2147483647 && s.len <= 2147483647 - at_raw else {
        return Span { file_id: file_id, at: 0, len: 0, line: line, col: col };
    }
    let at = at_raw as i32;
    db.text.append(s);
    return Span { file_id: file_id, at: at, len: s.len as i32, line: line, col: col };
}

fn record_diag(db: CompilerDb&, sp: Span, msg: const u8[:]) -> i32 {
    let msg_sp = put_text_at(db, msg, sp.file_id, sp.line, sp.col);
    let id = new_node(db, AstKind.DiagNote, sp);
    db.nodes[id].aux_span = msg_sp;
    return id;
}

fn count_diags(db: const CompilerDb&) -> i32 {
    var n: i32 = 0;
    for i in db.nodes.len {
        if db.nodes[i].kind == AstKind.DiagNote {
            n = inc_i32(n);
        }
    }
    return n;
}

fn text_of(db: const CompilerDb&, s: Span) -> const u8[:] {
    let at:   i64 = s.at;
    let slen: i64 = s.len;
    guard at >= 0 && slen >= 0 && at <= db.text.len else { return ""; }
    let tail = db.text[at..];
    guard slen <= tail.len else { return ""; }
    return tail[..slen];
}

fn file_path_of(db: const CompilerDb&, file_id: i32) -> const u8[:] {
    guard file_id >= 0 && file_id < db.files.len else { return "<unknown>"; }
    return text_of(db, db.files[file_id].path_span);
}

fn new_node(db: CompilerDb&, kind: AstKind, span: Span) -> i32 {
    let id = db.nodes.len as i32;
    db.nodes.push(AstNode { kind: kind, span: span, .. });
    return id;
}

fn append_child(db: CompilerDb&, parent: i32, child: i32) {
    guard parent >= 0 && parent < db.nodes.len && child >= 0 && child < db.nodes.len else { return; }
    let last = db.nodes[parent].last;
    db.nodes[child].parent = parent;
    db.nodes[child].prev = last;
    db.nodes[child].next = -1;
    if last >= 0 && last < db.nodes.len {
        db.nodes[last].next = child;
    } else {
        db.nodes[parent].first = child;
    }
    db.nodes[parent].last = child;
}

fn child_count(db: const CompilerDb&, parent: i32) -> i32 {
    guard parent >= 0 && parent < db.nodes.len else { return 0; }
    var cur = db.nodes[parent].first;
    for step in db.nodes.len {
        if cur < 0 || cur >= db.nodes.len {
            return step as i32;
        }
        cur = db.nodes[cur].next;
    }
    return 0;
}

fn nth_child(db: const CompilerDb&, parent: i32, idx: i32) -> i32 {
    guard parent >= 0 && parent < db.nodes.len && idx >= 0 else { return -1; }
    var cur = db.nodes[parent].first;
    for step in idx {
        guard cur >= 0 && cur < db.nodes.len else { return -1; }
        cur = db.nodes[cur].next;
    }
    return cur;
}

fn advance_preorder(db: const CompilerDb&, root: i32, cur: i32) -> i32 {
    guard cur >= 0 && cur < db.nodes.len else { return -1; }
    let first = db.nodes[cur].first;
    if first >= 0 {
        return first;
    }
    var p = cur;
    for climb in db.nodes.len {
        if p == root || p < 0 || p >= db.nodes.len {
            return -1;
        }
        let nxt = db.nodes[p].next;
        if nxt >= 0 {
            return nxt;
        }
        p = db.nodes[p].parent;
    }
    return -1;
}

fn subtree_node_count(db: const CompilerDb&, root: i32) -> i32 {
    guard root >= 0 && root < db.nodes.len else { return 0; }
    if db.nodes[root].kind == AstKind.FnDecl {
        let body = db.nodes[root].last;
        if body >= 0 && body < db.nodes.len {
            return child_count(db, body);
        }
    }
    var cur = root;
    for step in db.nodes.len {
        if cur < 0 {
            return step as i32;
        }
        cur = advance_preorder(db, root, cur);
    }
    return db.nodes.len as i32;
}

const SYM_IDX_COLLISION: i32 = -2;

fn sym_matches_name(db: const CompilerDb&, id: i32, name: const u8[:]) -> bool {
    guard id >= 0 && id < db.symbols.len else { return false; }
    let sym = db.symbols[id];
    return text_of(db, sym.qual_span) == name || text_of(db, sym.name_span) == name;
}

fn sym_is_global_kind(k: SymKind) -> bool {
    return k != SymKind.LocalSym && k != SymKind.ParamSym && k != SymKind.FieldSym
        && k != SymKind.TypeParamSym;
}

fn chain_overload_tail(db: CompilerDb&, head: i32, id: i32) {
    guard head >= 0 && head < db.symbols.len && head != id else { return; }
    var cur = head;
    for step in db.symbols.len {
        let nxt = db.symbols[cur].next_overload;
        if nxt == id { return; }
        if nxt < 0 || nxt >= db.symbols.len || nxt <= cur {
            db.symbols[cur].next_overload = id;
            return;
        }
        cur = nxt;
    }
}

fn index_sym_key(db: CompilerDb&, key: const u8[:], id: i32) {
    guard key.len > 0 else { return; }
    let h = hash(key);
    let e = db.sym_index.get(h);
    if e == null {
        db.sym_index.insert(h, id);
        return;
    }
    let existing: i32 = e;
    if existing == id || existing == SYM_IDX_COLLISION { return; }
    if existing >= 0 && sym_matches_name(db, existing, key) {
        chain_overload_tail(db, existing, id);
        return;
    }
    db.sym_index.insert(h, SYM_IDX_COLLISION);
}

fn add_symbol(db: CompilerDb&, sym: Symbol) -> i32 {
    let id = db.symbols.len as i32;
    let is_global = sym_is_global_kind(sym.kind);
    let name_sp = sym.name_span;
    let qual_sp = sym.qual_span;
    db.symbols.push(sym);
    if is_global {
        let nm = trim_ascii_ws(text_of(db, name_sp));
        index_sym_key(db, nm, id);
        let qn = trim_ascii_ws(text_of(db, qual_sp));
        if qn != nm {
            index_sym_key(db, qn, id);
        }
    }
    return id;
}

fn find_symbol_global(db: const CompilerDb&, bare_name: const u8[:]) -> i32 {
    guard bare_name.len > 0 else { return -1; }
    let e = db.sym_index.get(hash(bare_name));
    if e == null { return -1; }
    var cur: i32 = e;
    if cur >= 0 {
        for step in db.symbols.len {
            guard cur >= 0 && cur < db.symbols.len else { break; }
            if sym_is_global_kind(db.symbols[cur].kind)
                && trim_ascii_ws(text_of(db, db.symbols[cur].qual_span)) == bare_name {
                return cur;
            }
            let nxt = db.symbols[cur].next_overload;
            if nxt <= cur { break; }
            cur = nxt;
        }
        return -1;
    }
    if cur != SYM_IDX_COLLISION { return -1; }
    for i in db.symbols.len {
        let idx = i as i32;
        if !sym_is_global_kind(db.symbols[idx].kind) { continue; }
        let qn = trim_ascii_ws(text_of(db, db.symbols[idx].qual_span));
        if qn == bare_name { return idx; }
    }
    return -1;
}

fn find_symbol(db: CompilerDb&, name: const u8[:]) -> i32 {
    guard name.len > 0 else { return -1; }
    if slice_starts_with(name, "::") && name.len > 2 {
        return find_symbol_global(db, name[2..]);
    }
    let h = hash(name);
    let e = db.sym_index.get(h);
    if e == null { return -1; }
    let cached: i32 = e;
    if cached >= 0 && sym_matches_name(db, cached, name) {
        return cached;
    }
    if cached != SYM_IDX_COLLISION { return -1; }
    for i in db.symbols.len {
        let idx = i as i32;
        if !sym_is_global_kind(db.symbols[idx].kind) { continue; }
        if sym_matches_name(db, idx, name) { return idx; }
    }
    return -1;
}

fn resolve_ns_alias_dyn(db: const CompilerDb&, file_id: i32, name: const u8[:], out: u8[>..]&) -> bool {
    if slice_starts_with(name, "::") {
        out.clear();
        out.append(name);
        return false;
    }
    let sep = slice_find(name, "::");
    guard sep > 0 && add_i64(sep, 2) <= name.len
        && file_id >= 0 && file_id < db.files.len else { return false; }
    let mod_id = db.files[file_id].root_node;
    guard mod_id >= 0 && mod_id < db.nodes.len else { return false; }
    let prefix = trim_ascii_ws(name[..sep]);
    let rest = name[add_i64(sep, 2)..];
    var child = db.nodes[mod_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.Namespace && db.nodes[child].aux_span.len > 0 {
            if trim_ascii_ws(text_of(db, db.nodes[child].span)) == prefix {
                let target = trim_ascii_ws(text_of(db, db.nodes[child].aux_span));
                out.clear();
                out.append(target);
                out.append("::");
                out.append(rest);
                return true;
            }
        }
        child = db.nodes[child].next;
    }
    return false;
}

fn resolve_ns_alias(db: const CompilerDb&, file_id: i32, name: const u8[:], out: u8[..256]&) -> bool {
    var dyn: u8[>..] = [];
    guard resolve_ns_alias_dyn(db, file_id, name, dyn) else { return false; }
    guard dyn.len <= out.cap else { return false; }
    out.clear();
    for b in dyn {
        if out.len < out.cap { out.push(b); }
    }
    return true;
}

fn find_symbol_in_file(db: CompilerDb&, file_id: i32, name: const u8[:]) -> i32 {
    if slice_starts_with(name, "::") && name.len > 2 {
        return find_symbol_global(db, name[2..]);
    }
    var resolved: u8[>..] = [];
    if resolve_ns_alias_dyn(db, file_id, name, resolved) {
        return find_symbol(db, resolved[..]);
    }
    return find_symbol_near(db, file_id, name);
}

fn file_ns_of(db: const CompilerDb&, file_id: i32) -> const u8[:] {
    guard file_id >= 0 && file_id < db.files.len else { return ""; }
    return trim_ascii_ws(text_of(db, db.files[file_id].ns_span));
}

fn pick_near_in_chain(
    db:      const CompilerDb&,
    head:    i32,
    file_id: i32,
    cur_ns:  const u8[:],
    name:    const u8[:],
) -> i32 {
    var cur = head;
    var ns_match:  i32 = -1;
    var any_match: i32 = -1;
    for step in db.symbols.len {
        guard cur >= 0 && cur < db.symbols.len else { break; }
        if sym_is_global_kind(db.symbols[cur].kind) && sym_matches_name(db, cur, name) {
            if db.symbols[cur].span.file_id == file_id { return cur; }
            if ns_match < 0 && cur_ns.len > 0 && file_ns_of(db, db.symbols[cur].span.file_id) == cur_ns {
                ns_match = cur;
            }
            if any_match < 0 { any_match = cur; }
        }
        let nxt = db.symbols[cur].next_overload;
        if nxt <= cur { break; }
        cur = nxt;
    }
    if ns_match >= 0 { return ns_match; }
    return any_match;
}

fn find_symbol_near_collision(
    db:      const CompilerDb&,
    file_id: i32,
    cur_ns:  const u8[:],
    name:    const u8[:],
) -> i32 {
    var ns_match:  i32 = -1;
    var any_match: i32 = -1;
    for i in db.symbols.len {
        let idx = i as i32;
        if !sym_is_global_kind(db.symbols[idx].kind) { continue; }
        if !sym_matches_name(db, idx, name) { continue; }
        if db.symbols[idx].span.file_id == file_id { return idx; }
        if ns_match < 0 && cur_ns.len > 0 && file_ns_of(db, db.symbols[idx].span.file_id) == cur_ns {
            ns_match = idx;
        }
        if any_match < 0 { any_match = idx; }
    }
    if ns_match >= 0 { return ns_match; }
    return any_match;
}

fn find_symbol_near(db: CompilerDb&, file_id: i32, name: const u8[:]) -> i32 {
    guard name.len > 0 else { return -1; }
    let cur_ns = file_ns_of(db, file_id);
    if cur_ns.len > 0 && slice_find(name, "::") < 0 {
        var qbuf: u8[>..] = [];
        qbuf.append(cur_ns);
        qbuf.append("::");
        qbuf.append(name);
        let qe = db.sym_index.get(hash(qbuf[..]));
        if qe != null {
            let qc: i32 = qe;
            if qc >= 0 {
                let hit = pick_near_in_chain(db, qc, file_id, cur_ns, qbuf[..]);
                if hit >= 0 { return hit; }
            }
        }
    }
    let e = db.sym_index.get(hash(name));
    if e == null { return -1; }
    let cached: i32 = e;
    if cached >= 0 {
        return pick_near_in_chain(db, cached, file_id, cur_ns, name);
    }
    if cached != SYM_IDX_COLLISION { return -1; }
    return find_symbol_near_collision(db, file_id, cur_ns, name);
}

fn is_ws_char(b: u8) -> bool {
    return b == ' ' || b == '\t' || b == '\r' || b == '\n';
}

fn trim_ascii_ws(s: const u8[:]) -> const u8[:] {
    var cur = s;
    for step in s.len {
        guard cur.len > 0 && is_ws_char(cur[0]) else { break; }
        cur = cur[1..];
    }
    for step in s.len {
        let last = dec_i64(cur.len);
        guard last >= 0 && last < cur.len && is_ws_char(cur[last]) else { break; }
        cur = cur[..last];
    }
    return cur;
}

fn slice_starts_with(s: const u8[:], p: const u8[:]) -> bool {
    guard p.len >= 0 && p.len <= s.len else { return false; }
    return s[..p.len] == p;
}

fn slice_ends_with(s: const u8[:], sfx: const u8[:]) -> bool {
    guard sfx.len >= 0 && sfx.len <= s.len else { return false; }
    let off = sub_i64(s.len, sfx.len);
    guard off >= 0 && off <= s.len else { return false; }
    return s[off..] == sfx;
}

fn slice_find(s: const u8[:], sub: const u8[:]) -> i64 {
    if sub.len == 0 {
        return 0;
    }
    guard sub.len > 0 && sub.len <= s.len else { return -1; }
    for i in s.len {
        let tail = s[i..];
        guard sub.len <= tail.len else { return -1; }
        if tail[..sub.len] == sub {
            return i;
        }
    }
    return -1;
}

fn is_int_ty(k: TyKind) -> bool {
    return match k {
        I8 => true,
        I16 => true,
        I32 => true,
        I64 => true,
        U8 => true,
        U16 => true,
        U32 => true,
        U64 => true,
        _ => false,
    };
}

fn is_int_or_lit(k: TyKind) -> bool {
    return k == TyKind.IntLit || is_int_ty(k);
}

fn is_slice_or_buf_ty(k: TyKind) -> bool {
    return k == TyKind.ByteSlice || k == TyKind.ByteBuf || k == TyKind.Slice;
}

fn int_width(k: TyKind) -> i32 {
    return match k {
        I8 => 8,
        U8 => 8,
        I16 => 16,
        U16 => 16,
        I32 => 32,
        U32 => 32,
        I64 => 64,
        U64 => 64,
        _ => 0,
    };
}

fn is_signed_ty(k: TyKind) -> bool {
    return match k {
        I8 => true,
        I16 => true,
        I32 => true,
        I64 => true,
        _ => false,
    };
}

fn can_implicitly_widen(from: TyKind, to: TyKind) -> bool {
    if from == to { return true; }
    if from == TyKind.IntLit && is_int_ty(to) { return true; }
    if !is_int_ty(from) || !is_int_ty(to) { return false; }
    let fw = int_width(from);
    let tw = int_width(to);
    if is_signed_ty(from) == is_signed_ty(to) {
        return fw < tw;
    }
    if !is_signed_ty(from) && is_signed_ty(to) {
        return fw < tw;
    }
    return false;
}

fn unify_bin_int(a: TyKind, b: TyKind) -> TyKind {
    if a == TyKind.IntLit && b == TyKind.IntLit { return TyKind.IntLit; }
    if a == TyKind.IntLit && is_int_ty(b) { return b; }
    if b == TyKind.IntLit && is_int_ty(a) { return a; }
    if a == b && is_int_ty(a) { return a; }
    if can_implicitly_widen(a, b) { return b; }
    if can_implicitly_widen(b, a) { return a; }
    return TyKind.Unknown;
}

fn is_float_ty(k: TyKind) -> bool {
    return k == TyKind.F32 || k == TyKind.F64;
}

fn ty_kind_from_prim_name(base: const u8[:]) -> TyKind {
    if base == "bool" { return TyKind.Bool; }
    if base == "void" { return TyKind.Void; }
    if base == "i8" { return TyKind.I8; }
    if base == "i16" { return TyKind.I16; }
    if base == "i32" { return TyKind.I32; }
    if base == "i64" { return TyKind.I64; }
    if base == "u8" { return TyKind.U8; }
    if base == "u16" { return TyKind.U16; }
    if base == "u32" { return TyKind.U32; }
    if base == "u64" { return TyKind.U64; }
    return TyKind.Unknown;
}

fn ty_kind_from_prim_name_v2(base: const u8[:]) -> TyKind {
    let k = ty_kind_from_prim_name(base);
    if k != TyKind.Unknown { return k; }
    if base == "f32" { return TyKind.F32; }
    if base == "f64" { return TyKind.F64; }
    if base == "varint" { return TyKind.Varint; }
    return TyKind.Unknown;
}

fn primitive_val_type(base: const u8[:]) -> ValType {
    if base == "bool" { return ValType.Bool; }
    if base == "u8" { return ValType.U8; }
    if base == "u16" { return ValType.U16; }
    if base == "u32" { return ValType.U32; }
    if base == "u64" { return ValType.U64; }
    if base == "i8" { return ValType.I8; }
    if base == "i16" { return ValType.I16; }
    if base == "i32" { return ValType.I32; }
    if base == "i64" { return ValType.I64; }
    if base == "f32" { return ValType.F32; }
    if base == "f64" { return ValType.F64; }
    return ValType.Unknown;
}

fn find_outer_bracket(t: const u8[:]) -> i64 {
    var depth: i32 = 0;
    var lb:    i64 = -1;
    for i in t.len {
        let b = t[i];
        if b == '(' || b == '<' {
            depth = inc_i32(depth);
        } else if (b == ')' || b == '>') && depth > 0 {
            depth = dec_i32(depth);
        } else if b == '[' && depth == 0 {
            lb = i;
        }
    }
    return lb;
}

fn classify_array_suffix(inner: const u8[:]) -> ArrayKind {
    let s = trim_ascii_ws(inner);
    if s.len == 0 { return ArrayKind.Var; }
    if s == ":" { return ArrayKind.Slice; }
    if s == "varint" { return ArrayKind.Varint; }
    if s == ">.." { return ArrayKind.Grow; }
    if s == ">..<" { return ArrayKind.GrowShrink; }
    if s == ".." { return ArrayKind.Bounded; }
    if slice_starts_with(s, "..") && s.len > 2 { return ArrayKind.StaticCap; }
    return ArrayKind.Fixed;
}

fn classify_array_type(db: CompilerDb&, raw_type: const u8[:]) -> ArrayTypeInfo {
    var t = trim_ascii_ws(raw_type);
    let base_raw, is_ref = strip_ref_suffix_v2(t);
    var is_const = false;
    var inner_t = base_raw;
    if slice_starts_with(inner_t, "const ") {
        is_const = true;
        inner_t = trim_ascii_ws(inner_t[6..]);
    }
    if inner_t.len >= 2 && inner_t[0] == '(' && inner_t[dec_i64(inner_t.len)] == ')' {
        inner_t = trim_ascii_ws(inner_t[1..dec_i64(inner_t.len)]);
    }
    guard slice_ends_with(inner_t, "]") else {
        return ArrayTypeInfo { is_const: is_const, is_ref: is_ref, .. };
    }
    let lb = find_outer_bracket(inner_t);
    guard lb > 0 && inc_i64(lb) < inner_t.len else {
        return ArrayTypeInfo { is_const: is_const, is_ref: is_ref, .. };
    }
    let elem = trim_ascii_ws(inner_t[..lb]);
    let dim = trim_ascii_ws(inner_t[inc_i64(lb)..dec_i64(inner_t.len)]);
    let ak = classify_array_suffix(dim);
    return ArrayTypeInfo {
        kind:      ak,
        is_const:  is_const,
        is_ref:    is_ref,
        elem_span: put_text(db, elem),
        dim_span:  put_text(db, dim),
    };
}

fn container_val_type(base: const u8[:], is_ref: bool) -> ValType {
    var t = trim_ascii_ws(base);
    if t.len >= 2 && t[0] == '(' && t[dec_i64(t.len)] == ')' {
        t = trim_ascii_ws(t[1..dec_i64(t.len)]);
    }
    if slice_ends_with(t, "]") {
        let lb = find_outer_bracket(t);
        if lb > 0 && inc_i64(lb) < t.len {
            let elem = trim_ascii_ws(t[..lb]);
            let dim = trim_ascii_ws(t[inc_i64(lb)..dec_i64(t.len)]);
            let ak = classify_array_suffix(dim);
            if ak == ArrayKind.Slice {
                return if elem == "u8" { ValType.SliceU8 } else { ValType.FixedArray };
            }
            if ak == ArrayKind.Grow || ak == ArrayKind.GrowShrink { return ValType.GrowVec; }
            if ak == ArrayKind.Bounded || ak == ArrayKind.StaticCap { return ValType.BoundedVec; }
            if ak == ArrayKind.Fixed { return ValType.FixedArray; }
            return ValType.StructVal;
        }
    }
    if is_ref { return ValType.RefParam; }
    return ValType.StructVal;
}

fn split_match_pat(s: const u8[:]) -> const u8[:], const u8[:], bool {
    var in_quote = false;
    var escape = false;
    for i in s.len {
        let b = s[i];
        if in_quote {
            if escape {
                escape = false;
            } else if b == '\\' {
                escape = true;
            } else if b == '\'' {
                in_quote = false;
            }
            continue;
        }
        if b == '\'' {
            in_quote = true;
        } else if b == ',' {
            let tail = s[i..];
            return s[..i], tail[1..], true;
        }
    }
    return s, "", false;
}

fn split_at_str(s: const u8[:], sub: const u8[:]) -> const u8[:], const u8[:], bool {
    let idx = slice_find(s, sub);
    guard idx >= 0 && idx <= s.len else { return s, "", false; }
    let tail = s[idx..];
    guard sub.len >= 0 && sub.len <= tail.len else { return s[..idx], "", true; }
    return s[..idx], tail[sub.len..], true;
}

fn strip_ref_suffix_v2(t: const u8[:]) -> const u8[:], bool {
    var s = trim_ascii_ws(t);
    if slice_ends_with(s, "?") && s.len > 1 {
        s = trim_ascii_ws(s[..dec_i64(s.len)]);
    }
    if slice_ends_with(s, "&") && s.len > 1 {
        return trim_ascii_ws(s[..dec_i64(s.len)]), true;
    }
    let rel = slice_find(s, "&<");
    if rel > 0 && slice_ends_with(s, ">") {
        return trim_ascii_ws(s[..rel]), true;
    }
    return t, false;
}

fn strip_ref_suffix(t: const u8[:]) -> const u8[:], bool {
    return strip_ref_suffix_v2(t);
}

fn classify_val_type(raw_type: const u8[:]) -> ValType, bool {
    let trimmed = trim_ascii_ws(raw_type);
    let base_raw, is_ref = strip_ref_suffix_v2(trimmed);
    let lb = find_outer_bracket(base_raw);
    let is_outer_non_slice_arr = lb > 0 && slice_ends_with(base_raw, "]")
        && classify_array_suffix(base_raw[inc_i64(lb)..dec_i64(base_raw.len)]) != ArrayKind.Slice;
    let is_const = slice_starts_with(trimmed, "const ") && !is_outer_non_slice_arr;
    let is_mut_slice_view = !is_ref && !is_const && slice_ends_with(base_raw, "[:]");
    let is_ref_mut = (is_ref && !is_const) || is_mut_slice_view;
    let base = if slice_starts_with(base_raw, "const ") {
        trim_ascii_ws(base_raw[6..])
    } else {
        base_raw
    };
    let prim = primitive_val_type(base);
    if prim != ValType.Unknown {
        return prim, is_ref_mut;
    }
    return container_val_type(base, is_ref_mut), is_ref_mut;
}

fn strip_ns_prefix(s: const u8[:]) -> const u8[:] {
    var rest = trim_ascii_ws(s);
    for step in 8 {
        let idx = slice_find(rest, "::");
        guard idx >= 0 && add_i64(idx, 2) <= rest.len else { break; }
        let after = add_i64(idx, 2);
        rest = rest[after..];
    }
    return trim_ascii_ws(rest);
}

fn is_minmax_builtin(name: const u8[:]) -> bool {
    let base = strip_ns_prefix(name);
    return base == "min" || base == "max";
}

fn is_bit_builtin(name: const u8[:]) -> bool {
    let base = strip_ns_prefix(name);
    return base == "clz" || base == "ctz" || base == "popcount";
}

fn is_mulhi_u64_builtin(name: const u8[:]) -> bool {
    return strip_ns_prefix(name) == "mulhi_u64";
}

fn is_read_u64le_builtin(name: const u8[:]) -> bool {
    return strip_ns_prefix(name) == "read_u64le";
}

fn is_ct_barrier_builtin(name: const u8[:]) -> bool {
    let base = strip_ns_prefix(name);
    return base == "ct_barrier_u8" || base == "ct_barrier_u32" || base == "ct_barrier_u64";
}

fn is_bounded_byte_vec_ty(t: const u8[:]) -> bool {
    guard slice_starts_with(t, "u8[..") && slice_ends_with(t, "]") else { return false; }
    guard t.len > 6 else { return false; }
    let inner = t[5..dec_i64(t.len)];
    for b in inner {
        guard b >= '0' && b <= '9' else { return false; }
    }
    return true;
}

fn is_bounded_vec_ty(t: const u8[:]) -> bool {
    let s = trim_ascii_ws(t);
    guard slice_ends_with(s, "]") else { return false; }
    let lb = find_outer_bracket(s);
    guard lb > 0 && inc_i64(lb) < s.len else { return false; }
    let ak = classify_array_suffix(s[inc_i64(lb)..dec_i64(s.len)]);
    return ak == ArrayKind.Bounded || ak == ArrayKind.StaticCap;
}

fn split_fixed_array_ty(t: const u8[:]) -> const u8[:], bool {
    guard slice_ends_with(t, "]") && t.len >= 4 else { return "", false; }
    let lb = find_outer_bracket(t);
    guard lb > 0 && add_i64(lb, 2) < t.len else { return "", false; }
    let dim = trim_ascii_ws(t[inc_i64(lb)..dec_i64(t.len)]);
    guard dim.len > 0 else { return "", false; }
    for b in dim {
        guard b >= '0' && b <= '9' else { return "", false; }
    }
    return trim_ascii_ws(t[..lb]), true;
}

fn split_fixed_array_ty_v2(t: const u8[:]) -> const u8[:], const u8[:], bool {
    let s = trim_ascii_ws(t);
    guard slice_ends_with(s, "]") && s.len >= 4 else { return "", "", false; }
    let lb = find_outer_bracket(s);
    guard lb > 0 && add_i64(lb, 2) < s.len else { return "", "", false; }
    let dim = trim_ascii_ws(s[inc_i64(lb)..dec_i64(s.len)]);
    let ak = classify_array_suffix(dim);
    guard ak == ArrayKind.Fixed && dim.len > 0 else { return "", "", false; }
    return trim_ascii_ws(s[..lb]), dim, true;
}

fn count_fn_params(db: const CompilerDb&, fn_node: i32) -> i32 {
    guard fn_node >= 0 && fn_node < db.nodes.len else { return 0; }
    var count: i32 = 0;
    var child = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            count = inc_i32(count);
        }
        child = db.nodes[child].next;
    }
    return count;
}

// The parameters a call must write: those before the first with a default
// (goose_spec.md §7.1; the parameters after one with a default have
// defaults too).
fn count_required_params(db: const CompilerDb&, fn_node: i32) -> i32 {
    guard fn_node >= 0 && fn_node < db.nodes.len else { return 0; }
    var count: i32 = 0;
    var child = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            if (db.nodes[child].extra_flags & PARAM_FLAG_HAS_DEFAULT) != 0 { return count; }
            count = inc_i32(count);
        }
        child = db.nodes[child].next;
    }
    return count;
}

// Whether a call of `argc` arguments may call the function: it writes every
// parameter without a default and leaves out only trailing defaulted ones.
fn fn_accepts_argc(db: const CompilerDb&, fn_node: i32, argc: i32) -> bool {
    return argc >= count_required_params(db, fn_node) && argc <= count_fn_params(db, fn_node);
}

fn count_call_args(db: const CompilerDb&, call_node: i32) -> i32 {
    guard call_node >= 0 && call_node < db.nodes.len else { return 0; }
    var count: i32 = 0;
    var child = db.nodes[call_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        count = inc_i32(count);
        child = db.nodes[child].next;
    }
    return count;
}

fn is_scalar_builtin_name(name: const u8[:]) -> bool {
    return is_minmax_builtin(name) || is_bit_builtin(name) || is_mulhi_u64_builtin(name)
        || is_read_u64le_builtin(name) || is_ct_barrier_builtin(name);
}

fn glob_match(pattern: const u8[:], text: const u8[:]) -> bool {
    if pattern == "*" {
        return true;
    }
    var pi:      i64 = 0;
    var ti:      i64 = 0;
    var star_pi: i64 = -1;
    var star_ti: i64 = 0;
    let max_steps = add_i64(add_i64(pattern.len, text.len), mul_u64(pattern.len as u64, text.len as u64) as i64) + 1;
    for step in max_steps {
        if ti >= text.len { break; }
        if pi < pattern.len && pattern[pi] == '*' {
            star_pi = pi;
            star_ti = ti;
            pi = inc_i64(pi);
        } else if pi < pattern.len && pattern[pi] == text[ti] {
            pi = inc_i64(pi);
            ti = inc_i64(ti);
        } else if star_pi >= 0 {
            star_ti = inc_i64(star_ti);
            ti = star_ti;
            pi = inc_i64(star_pi);
        } else {
            return false;
        }
    }
    for step in pattern.len {
        if pi >= pattern.len || pattern[pi] != '*' { break; }
        pi = inc_i64(pi);
    }
    return pi == pattern.len && ti == text.len;
}
