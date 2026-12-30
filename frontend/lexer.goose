// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Comment-stripping Goose lexer with 1-based line and column tracking.

import std;
import model.db;
import config.loader;

const LEX_ERR_NONE:           u8 = 0;
const LEX_ERR_UNTERM_COMMENT: u8 = 1;
const LEX_ERR_UNTERM_STR:     u8 = 2;
const LEX_ERR_BAD_ESCAPE:     u8 = 3;
const LEX_ERR_BAD_NUMBER:     u8 = 4;
const LEX_ERR_BINARY_NUMBER:  u8 = 5;
const LEX_ERR_NUMBER_RANGE:   u8 = 6;
const LEX_ERR_CHAR_LEN:       u8 = 7;
const LEX_ERR_RAW_OPEN:       u8 = 8;
const LEX_ERR_RAW_CLOSE:      u8 = 9;
const LEX_ERR_RAW_MARGIN:     u8 = 10;
const LEX_ERR_ILLEGAL_CHAR:   u8 = 11;
const LEX_ERR_HEX_RANGE:      u8 = 12;

struct LexCursor {
    file_id:  i32 = 0,
    base_at:  i32 = 0,
    pos:      i64 = 0,
    line:     i32 = 1,
    col:      i32 = 1,
    err_code: u8  = 0,
    err_pos:  i64 = 0,
    err_line: i32 = 1,
    err_col:  i32 = 1,
    err_byte: u8  = 0,
}

fn lex_set_err(c: LexCursor&, code: u8, pos: i64, line: i32, col: i32) {
    if c.err_code == LEX_ERR_NONE {
        c.err_code = code;
        c.err_pos = pos;
        c.err_line = line;
        c.err_col = col;
    }
}

fn lex_byte_at(src: const u8[:], pos: i64) -> u8 {
    guard pos >= 0 && pos < src.len else { return 0; }
    return src[pos];
}

fn lex_slice(src: const u8[:], start: i64, end: i64) -> const u8[:] {
    guard start >= 0 && end >= start && start <= src.len else { return ""; }
    let tail = src[start..];
    let n = sub_i64(end, start);
    guard n >= 0 && n <= tail.len else { return ""; }
    return tail[..n];
}

fn is_ident_start(b: u8) -> bool {
    return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_';
}

fn is_ident_cont(b: u8) -> bool {
    return is_ident_start(b) || (b >= '0' && b <= '9');
}

fn is_digit_byte(b: u8) -> bool {
    return b >= '0' && b <= '9';
}

fn is_hex_byte(b: u8) -> bool {
    return is_digit_byte(b) || (b >= 'a' && b <= 'f') || (b >= 'A' && b <= 'F');
}

fn is_digit_for_base(b: u8, base: u8) -> bool {
    if base == 16 { return is_hex_byte(b); }
    return is_digit_byte(b);
}

fn lex_step_one(src: const u8[:], c: LexCursor&) {
    let b = lex_byte_at(src, c.pos);
    c.pos = inc_i64(c.pos);
    if b == '\n' {
        c.line = inc_i32(c.line);
        c.col = 1;
    } else {
        c.col = inc_i32(c.col);
    }
}

fn lex_step_n(src: const u8[:], c: LexCursor&, count: i64) {
    for i in count {
        lex_step_one(src, c);
    }
}

fn skip_line_comment(src: const u8[:], c: LexCursor&) {
    lex_step_n(src, c, 2);
    let rem = sub_i64(src.len, c.pos);
    for step in rem {
        let b = lex_byte_at(src, c.pos);
        if b == 0 || b == '\n' {
            return;
        }
        lex_step_one(src, c);
    }
}

fn skip_block_comment(src: const u8[:], c: LexCursor&) {
    let start_pos = c.pos;
    let start_line = c.line;
    let start_col = c.col;
    lex_step_n(src, c, 2);
    var depth: i32 = 1;
    let rem = sub_i64(src.len, c.pos);
    for step in rem {
        guard c.pos < src.len else { break; }
        let b0 = lex_byte_at(src, c.pos);
        let b1 = lex_byte_at(src, inc_i64(c.pos));
        if b0 == '/' && b1 == '*' {
            lex_step_n(src, c, 2);
            depth = inc_i32(depth);
        } else if b0 == '*' && b1 == '/' {
            lex_step_n(src, c, 2);
            depth = dec_i32(depth);
            if depth == 0 { return; }
        } else {
            lex_step_one(src, c);
        }
    }
    if depth > 0 {
        lex_set_err(c, LEX_ERR_UNTERM_COMMENT, start_pos, start_line, start_col);
    }
}

fn skip_ws_and_comments(src: const u8[:], c: LexCursor&) {
    let rem = sub_i64(src.len, c.pos);
    for step in rem {
        guard c.pos < src.len else { return; }
        let b0 = lex_byte_at(src, c.pos);
        let b1 = lex_byte_at(src, inc_i64(c.pos));
        if b0 == ' ' || b0 == '\t' || b0 == '\r' || b0 == '\n' {
            lex_step_one(src, c);
        } else if b0 == '/' && b1 == '/' {
            skip_line_comment(src, c);
        } else if b0 == '/' && b1 == '*' {
            skip_block_comment(src, c);
        } else {
            return;
        }
    }
}

fn classify_keyword_a(word: const u8[:]) -> u8 {
    if word == "namespace" { return TOK_NAMESPACE; }
    if word == "import" { return TOK_IMPORT; }
    if word == "from" { return TOK_FROM; }
    if word == "const" { return TOK_CONST; }
    if word == "let" { return TOK_LET; }
    if word == "var" { return TOK_VAR; }
    if word == "fn" { return TOK_FN; }
    if word == "inline" { return TOK_INLINE; }
    if word == "checkfree" { return TOK_CHECKFREE; }
    if word == "recursive" { return TOK_RECURSIVE; }
    if word == "struct" { return TOK_STRUCT; }
    return TOK_IDENT;
}

fn classify_keyword_b(word: const u8[:]) -> u8 {
    if word == "root" { return TOK_ROOT; }
    if word == "enum" { return TOK_ENUM; }
    if word == "type" { return TOK_TYPE; }
    if word == "guard" { return TOK_GUARD; }
    if word == "else" { return TOK_ELSE; }
    if word == "defer" { return TOK_DEFER; }
    if word == "if" { return TOK_IF; }
    if word == "match" { return TOK_MATCH; }
    if word == "for" { return TOK_FOR; }
    if word == "in" { return TOK_IN; }
    return TOK_IDENT;
}

fn classify_keyword_c(word: const u8[:]) -> u8 {
    if word == "simd" { return TOK_SIMD; }
    if word == "deprecated" { return TOK_DEPRECATED; }
    if word == "trusted" { return TOK_TRUSTED; }
    if word == "coro" { return TOK_CORO; }
    if word == "thread_fn" { return TOK_THREAD_FN; }
    if word == "linear" { return TOK_LINEAR; }
    if word == "reusable" { return TOK_REUSABLE; }
    if word == "block" { return TOK_BLOCK; }
    if word == "null" { return TOK_NULL; }
    if word == "self" { return TOK_SELF; }
    if word == "yield" { return TOK_YIELD; }
    if word == "resume" { return TOK_RESUME; }
    return TOK_IDENT;
}

fn classify_keyword(word: const u8[:]) -> u8 {
    let ka = classify_keyword_a(word);
    if ka != TOK_IDENT { return ka; }
    let kb = classify_keyword_b(word);
    if kb != TOK_IDENT { return kb; }
    let kc = classify_keyword_c(word);
    if kc != TOK_IDENT { return kc; }
    if word == "while" { return TOK_WHILE; }
    if word == "loop" { return TOK_LOOP; }
    if word == "return" { return TOK_RETURN; }
    if word == "break" { return TOK_BREAK; }
    if word == "continue" { return TOK_CONTINUE; }
    if word == "as" { return TOK_AS; }
    if word == "true" { return TOK_TRUE; }
    if word == "false" { return TOK_FALSE; }
    if word == "extern" { return TOK_EXTERN; }
    if word == "export" { return TOK_EXPORT; }
    return TOK_IDENT;
}

fn make_lex_span(c: const LexCursor&, start_pos: i64, start_line: i32, start_col: i32) -> Span {
    let offset = start_pos as i32;
    let length = sub_i64(c.pos, start_pos) as i32;
    return Span {
        file_id: c.file_id,
        at:      add_i32(c.base_at, offset),
        len:     length,
        line:    start_line,
        col:     start_col,
    };
}

fn scan_ident_or_kw(src: const u8[:], c: LexCursor&) -> Token {
    let start_pos = c.pos;
    let start_line = c.line;
    let start_col = c.col;
    let rem = sub_i64(src.len, c.pos);
    for step in rem {
        let b = lex_byte_at(src, c.pos);
        if !is_ident_cont(b) {
            break;
        }
        lex_step_one(src, c);
    }
    let word = lex_slice(src, start_pos, c.pos);
    var kind = classify_keyword(word);
    if kind == TOK_AS && lex_byte_at(src, c.pos) == '!' && lex_byte_at(src, inc_i64(c.pos)) != '=' {
        lex_step_one(src, c);
        kind = TOK_AS_BANG;
    }
    return Token { kind: kind, span: make_lex_span(c, start_pos, start_line, start_col) };
}

fn scan_digit_run(src: const u8[:], c: LexCursor&, base: u8, start_pos: i64, start_line: i32, start_col: i32) -> i32 {
    var digits: i32 = 0;
    var prev_us = false;
    let rem = sub_i64(src.len, c.pos);
    for step in rem {
        let b = lex_byte_at(src, c.pos);
        if b == '_' {
            if digits == 0 || prev_us {
                lex_set_err(c, LEX_ERR_BAD_NUMBER, start_pos, start_line, start_col);
            }
            prev_us = true;
            lex_step_one(src, c);
        } else if is_digit_for_base(b, base) {
            prev_us = false;
            digits = inc_i32(digits);
            lex_step_one(src, c);
        } else {
            break;
        }
    }
    if prev_us {
        lex_set_err(c, LEX_ERR_BAD_NUMBER, start_pos, start_line, start_col);
    }
    return digits;
}

fn scan_exponent(src: const u8[:], c: LexCursor&, start_pos: i64, start_line: i32, start_col: i32) {
    lex_step_one(src, c);
    let sign = lex_byte_at(src, c.pos);
    if sign == '+' || sign == '-' {
        lex_step_one(src, c);
    }
    let exp_digits = scan_digit_run(src, c, 10, start_pos, start_line, start_col);
    if exp_digits == 0 {
        lex_set_err(c, LEX_ERR_BAD_NUMBER, start_pos, start_line, start_col);
    }
}

// Whether `e` at `pos` starts a decimal exponent: digits after it, or a sign
// and digits. Otherwise the number ends before it (`1else`), as in goose.
fn at_decimal_exponent(src: const u8[:], pos: i64) -> bool {
    let b = lex_byte_at(src, pos);
    guard b == 'e' || b == 'E' else { return false; }
    let s = lex_byte_at(src, inc_i64(pos));
    if is_digit_byte(s) { return true; }
    return (s == '+' || s == '-') && is_digit_byte(lex_byte_at(src, add_i64(pos, 2)));
}

fn digit_value(b: u8) -> u64 {
    if is_digit_byte(b) { return b - '0'; }
    if b >= 'a' && b <= 'f' { return b - 'a' + 10; }
    return b - 'A' + 10;
}

// Whether an integer literal's digits, `_` aside, make a value of at most
// 64 bits: goose rejects a larger one (goose_spec.md §2).
fn int_digits_fit_u64(digits: const u8[:], base: u64) -> bool {
    var v: u64 = 0;
    for b in digits {
        if b == '_' { continue; }
        let d = digit_value(b);
        guard v <= (18446744073709551615 - d) / base else { return false; }
        v = v * base + d;
    }
    return true;
}

// A keyword goose reads after an operand, which a number may run into
// (`1as u8`, `guard n == 0else`, `return 1from f`): the number ends before it.
fn ends_number(word: const u8[:]) -> bool {
    return word == "as" || word == "else" || word == "from";
}

// A name run into a number's digits is no part of goose's number, nor a
// token goose allows after one: `0b101` (Goose has no binary literals),
// `12ab`. The name is taken into the literal, which is an error.
fn scan_number_suffix(src: const u8[:], c: LexCursor&, start_pos: i64, start_line: i32, start_col: i32) {
    guard is_ident_cont(lex_byte_at(src, c.pos)) else { return; }
    let word_pos = c.pos;
    var word_end = c.pos;
    for step in sub_i64(src.len, c.pos) {
        guard is_ident_cont(lex_byte_at(src, word_end)) else { break; }
        word_end = inc_i64(word_end);
    }
    let word = lex_slice(src, word_pos, word_end);
    if ends_number(word) { return; }
    let binary = lex_slice(src, start_pos, word_pos) == "0" && (slice_starts_with(word, "b") || slice_starts_with(word, "B"));
    lex_set_err(c, if binary { LEX_ERR_BINARY_NUMBER } else { LEX_ERR_BAD_NUMBER }, start_pos, start_line, start_col);
    lex_step_n(src, c, sub_i64(word_end, word_pos));
}

// `0x` or `0X` before a number's digits: base 16, else 10.
fn scan_number_base(src: const u8[:], c: LexCursor&) -> u8 {
    guard lex_byte_at(src, c.pos) == '0' else { return 10; }
    let nxt = lex_byte_at(src, inc_i64(c.pos));
    guard nxt == 'x' || nxt == 'X' else { return 10; }
    lex_step_n(src, c, 2);
    return 16;
}

fn scan_number(src: const u8[:], c: LexCursor&) -> Token {
    let start_pos = c.pos;
    let start_line = c.line;
    let start_col = c.col;
    let base = scan_number_base(src, c);
    var is_float = false;
    let digits_pos = c.pos;
    let int_digits = scan_digit_run(src, c, base, start_pos, start_line, start_col);
    if int_digits == 0 {
        lex_set_err(c, LEX_ERR_BAD_NUMBER, start_pos, start_line, start_col);
    }
    let digits_end = c.pos;
    if lex_byte_at(src, c.pos) == '.' && is_digit_for_base(lex_byte_at(src, inc_i64(c.pos)), base) {
        is_float = true;
        lex_step_one(src, c);
        scan_digit_run(src, c, base, start_pos, start_line, start_col);
    }
    let exp_b = lex_byte_at(src, c.pos);
    if base == 10 && at_decimal_exponent(src, c.pos) {
        is_float = true;
        scan_exponent(src, c, start_pos, start_line, start_col);
    } else if base == 16 && (exp_b == 'p' || exp_b == 'P') {
        is_float = true;
        scan_exponent(src, c, start_pos, start_line, start_col);
    } else if base == 16 && is_float {
        lex_set_err(c, LEX_ERR_BAD_NUMBER, start_pos, start_line, start_col);
    }
    if !is_float && !int_digits_fit_u64(lex_slice(src, digits_pos, digits_end), base) {
        lex_set_err(c, if base == 16 { LEX_ERR_HEX_RANGE } else { LEX_ERR_NUMBER_RANGE }, start_pos, start_line, start_col);
    }
    scan_number_suffix(src, c, start_pos, start_line, start_col);
    let kind = if is_float { TOK_FLOAT } else { TOK_NUMBER };
    return Token { kind: kind, span: make_lex_span(c, start_pos, start_line, start_col) };
}

fn at_raw_quotes(src: const u8[:], pos: i64) -> bool {
    return lex_byte_at(src, pos) == '"' && lex_byte_at(src, inc_i64(pos)) == '"' && lex_byte_at(src, add_i64(pos, 2)) == '"';
}

fn is_blank_line(line: const u8[:]) -> bool {
    for b in line {
        guard b == ' ' || b == '\t' || b == '\r' else { return false; }
    }
    return true;
}

fn is_indentation(s: const u8[:]) -> bool {
    for b in s {
        guard b == ' ' || b == '\t' else { return false; }
    }
    return true;
}

// Whether a """ string, `pos` just past its opening quotes, spans lines:
// nothing but spaces and tabs before the end of the opening line.
fn raw_string_spans_lines(src: const u8[:], pos: i64) -> bool {
    var p = pos;
    for step in sub_i64(src.len, pos) {
        let b = lex_byte_at(src, p);
        guard b == ' ' || b == '\t' || b == '\r' else { break; }
        p = inc_i64(p);
    }
    return lex_byte_at(src, p) == '\n';
}

// The rest of a """ string on one line: its text lies between the quotes,
// which no line break may (goose_spec.md §2).
fn scan_raw_line(src: const u8[:], c: LexCursor&) -> bool {
    for step in sub_i64(src.len, c.pos) {
        guard c.pos < src.len else { break; }
        if at_raw_quotes(src, c.pos) {
            lex_step_n(src, c, 3);
            return true;
        }
        if lex_byte_at(src, c.pos) == '\n' {
            lex_set_err(c, LEX_ERR_RAW_OPEN, c.pos, c.line, c.col);
        }
        lex_step_one(src, c);
    }
    return false;
}

// Where the line holding `pos` starts.
fn line_start_of(src: const u8[:], pos: i64) -> i64 {
    var p = pos;
    for step in pos {
        guard p > 0 && lex_byte_at(src, dec_i64(p)) != '\n' else { break; }
        p = dec_i64(p);
    }
    return p;
}

// One line of a multi-line """ string, the cursor at its start: unless it is
// blank, it starts with the margin, the indentation of the closing quotes.
fn scan_raw_text_line(src: const u8[:], c: LexCursor&, margin: const u8[:], check: bool) {
    var e = c.pos;
    for step in sub_i64(src.len, c.pos) {
        guard e < src.len && lex_byte_at(src, e) != '\n' else { break; }
        e = inc_i64(e);
    }
    let line = lex_slice(src, c.pos, e);
    if check && !slice_starts_with(line, margin) && !is_blank_line(line) {
        lex_set_err(c, LEX_ERR_RAW_MARGIN, c.pos, c.line, c.col);
    }
    lex_step_n(src, c, inc_i64(sub_i64(e, c.pos)));
}

// The rest of a """ string over lines (goose_spec.md §2): the opening quotes
// end their line, the closing ones start theirs after nothing but
// indentation, and each line between that is not blank starts with it.
fn scan_raw_lines(src: const u8[:], c: LexCursor&) -> bool {
    var close: i64 = -1;
    for i in sub_i64(src.len, c.pos) {
        if at_raw_quotes(src, add_i64(c.pos, i)) {
            close = add_i64(c.pos, i);
            break;
        }
    }
    guard close >= 0 else {
        lex_step_n(src, c, sub_i64(src.len, c.pos));
        return false;
    }
    let margin_at = line_start_of(src, close);
    let margin = lex_slice(src, margin_at, close);
    let margin_ok = is_indentation(margin);
    for step in sub_i64(close, c.pos) {
        let b = lex_byte_at(src, c.pos);
        lex_step_one(src, c);
        if b == '\n' { break; }
    }
    for step in sub_i64(margin_at, c.pos) {
        guard c.pos < margin_at else { break; }
        scan_raw_text_line(src, c, margin, margin_ok);
    }
    if !margin_ok {
        lex_set_err(c, LEX_ERR_RAW_CLOSE, c.pos, c.line, c.col);
    }
    lex_step_n(src, c, add_i64(sub_i64(close, c.pos), 3));
    return true;
}

fn scan_raw_string(src: const u8[:], c: LexCursor&) -> Token {
    let start_pos = c.pos;
    let start_line = c.line;
    let start_col = c.col;
    lex_step_n(src, c, 3);
    let closed = if raw_string_spans_lines(src, c.pos) { scan_raw_lines(src, c) } else { scan_raw_line(src, c) };
    if !closed {
        lex_set_err(c, LEX_ERR_UNTERM_STR, start_pos, start_line, start_col);
    }
    return Token { kind: TOK_RAW_STRING, span: make_lex_span(c, start_pos, start_line, start_col) };
}

fn scan_escape(src: const u8[:], c: LexCursor&, start_line: i32, start_col: i32) {
    guard c.pos < src.len else {
        lex_set_err(c, LEX_ERR_UNTERM_STR, c.pos, start_line, start_col);
        return;
    }
    let esc_pos = c.pos;
    let esc_line = c.line;
    let esc_col = c.col;
    let e = lex_byte_at(src, c.pos);
    lex_step_one(src, c);
    if e == 'n' || e == 't' || e == 'r' || e == '0' || e == '\\' || e == '"' || e == '\'' {
        return;
    }
    if e == 'x' {
        let h0 = lex_byte_at(src, c.pos);
        let h1 = lex_byte_at(src, inc_i64(c.pos));
        if is_hex_byte(h0) && is_hex_byte(h1) {
            lex_step_n(src, c, 2);
            return;
        }
    }
    lex_set_err(c, LEX_ERR_BAD_ESCAPE, esc_pos, esc_line, esc_col);
}

// A string literal, which ends on its line (goose_spec.md §2).
fn scan_string(src: const u8[:], c: LexCursor&) -> Token {
    let start_pos = c.pos;
    let start_line = c.line;
    let start_col = c.col;
    lex_step_one(src, c);
    var closed = false;
    let rem = sub_i64(src.len, c.pos);
    for step in rem {
        let b = lex_byte_at(src, c.pos);
        guard c.pos < src.len && b != '\n' else { break; }
        lex_step_one(src, c);
        if b == '\\' {
            scan_escape(src, c, start_line, start_col);
        } else if b == '"' {
            closed = true;
            break;
        }
    }
    if !closed {
        lex_set_err(c, LEX_ERR_UNTERM_STR, start_pos, start_line, start_col);
    }
    return Token { kind: TOK_STRING, span: make_lex_span(c, start_pos, start_line, start_col) };
}

// Past a character literal holding more than one byte: on to its closing
// quote on the line, if it has one, so that the rest is no tokens.
fn skip_to_char_close(src: const u8[:], c: LexCursor&) {
    for step in sub_i64(src.len, c.pos) {
        let b = lex_byte_at(src, c.pos);
        guard c.pos < src.len && b != '\n' else { return; }
        lex_step_one(src, c);
        if b == '\'' { return; }
    }
}

// A character literal: one byte or one escape between quotes, as goose
// reads it (`'\''`, and `'''` too).
fn scan_char(src: const u8[:], c: LexCursor&) -> Token {
    let start_pos = c.pos;
    let start_line = c.line;
    let start_col = c.col;
    lex_step_one(src, c);
    let b = lex_byte_at(src, c.pos);
    if c.pos >= src.len || b == '\n' {
        lex_set_err(c, LEX_ERR_UNTERM_STR, start_pos, start_line, start_col);
        return Token { kind: TOK_CHAR, span: make_lex_span(c, start_pos, start_line, start_col) };
    }
    lex_step_one(src, c);
    if b == '\\' {
        scan_escape(src, c, start_line, start_col);
    }
    if c.pos < src.len && lex_byte_at(src, c.pos) == '\'' {
        lex_step_one(src, c);
    } else {
        lex_set_err(c, LEX_ERR_CHAR_LEN, start_pos, start_line, start_col);
        skip_to_char_close(src, c);
    }
    return Token { kind: TOK_CHAR, span: make_lex_span(c, start_pos, start_line, start_col) };
}

fn match_multi_op_long(s4: const u8[:], s3: const u8[:]) -> u8, i64 {
    if s4 == ">..<" { return TOK_GROWSHRINK, 4; }
    if s3 == ">.." { return TOK_GROW, 3; }
    if s3 == ".==" { return TOK_REF_EQ, 3; }
    if s3 == ".!=" { return TOK_REF_NE, 3; }
    if s3 == "<<=" { return TOK_SHLEQ, 3; }
    if s3 == ">>=" { return TOK_SHREQ, 3; }
    return 0, 0;
}

fn match_multi_op_pair_a(s2: const u8[:]) -> u8 {
    if s2 == ".=" { return TOK_REBIND; }
    if s2 == ".." { return TOK_DOTDOT; }
    if s2 == "::" { return TOK_COLONCOLON; }
    if s2 == "->" { return TOK_ARROW; }
    if s2 == "=>" { return TOK_FATARROW; }
    if s2 == "<<" { return TOK_SHL; }
    if s2 == ">>" { return TOK_SHR; }
    if s2 == "<=" { return TOK_LE; }
    if s2 == ">=" { return TOK_GE; }
    if s2 == "==" { return TOK_EQ; }
    if s2 == "!=" { return TOK_NE; }
    return 0;
}

fn match_multi_op_pair_b(s2: const u8[:]) -> u8 {
    if s2 == "&&" { return TOK_ANDAND; }
    if s2 == "||" { return TOK_OROR; }
    if s2 == "+=" { return TOK_PLUSEQ; }
    if s2 == "-=" { return TOK_MINUSEQ; }
    if s2 == "*=" { return TOK_MULEQ; }
    if s2 == "/=" { return TOK_DIVEQ; }
    if s2 == "%=" { return TOK_MODEQ; }
    if s2 == "|=" { return TOK_OREQ; }
    if s2 == "&=" { return TOK_ANDEQ; }
    if s2 == "^=" { return TOK_XOREQ; }
    if s2 == "++" { return TOK_INC; }
    if s2 == "--" { return TOK_DEC; }
    return 0;
}

fn match_single_punct(b: u8) -> u8 {
    if b == '(' { return TOK_LPAREN; }
    if b == ')' { return TOK_RPAREN; }
    if b == '[' { return TOK_LBRACKET; }
    if b == ']' { return TOK_RBRACKET; }
    if b == '{' { return TOK_LCURLY; }
    if b == '}' { return TOK_RCURLY; }
    if b == ';' { return TOK_SEMI; }
    if b == ',' { return TOK_COMMA; }
    if b == ':' { return TOK_COLON; }
    if b == '.' { return TOK_DOT; }
    if b == '<' { return TOK_LT; }
    if b == '>' { return TOK_GT; }
    return 0;
}

fn match_single_op(b: u8) -> u8 {
    let p = match_single_punct(b);
    if p != 0 { return p; }
    if b == '=' { return TOK_ASSIGN; }
    if b == '+' { return TOK_PLUS; }
    if b == '-' { return TOK_MINUS; }
    if b == '*' { return TOK_MUL; }
    if b == '/' { return TOK_DIV; }
    if b == '%' { return TOK_MOD; }
    if b == '&' { return TOK_AMP; }
    if b == '|' { return TOK_PIPE; }
    if b == '^' { return TOK_CARET; }
    if b == '!' { return TOK_BANG; }
    if b == '~' { return TOK_TILDE; }
    if b == '?' { return TOK_QUESTION; }
    return TOK_OTHER;
}

fn scan_operator(src: const u8[:], c: LexCursor&) -> Token {
    let start_pos = c.pos;
    let start_line = c.line;
    let start_col = c.col;
    let s4 = lex_slice(src, c.pos, add_i64(c.pos, 4));
    let s3 = lex_slice(src, c.pos, add_i64(c.pos, 3));
    let s2 = lex_slice(src, c.pos, add_i64(c.pos, 2));

    let k_long, n_long = match_multi_op_long(s4, s3);
    if n_long > 0 {
        lex_step_n(src, c, n_long);
        return Token { kind: k_long, span: make_lex_span(c, start_pos, start_line, start_col) };
    }
    let ka = match_multi_op_pair_a(s2);
    let kb = if ka != 0 { ka } else { match_multi_op_pair_b(s2) };
    if kb != 0 {
        lex_step_n(src, c, 2);
        return Token { kind: kb, span: make_lex_span(c, start_pos, start_line, start_col) };
    }
    let ks = match_single_op(lex_byte_at(src, c.pos));
    if ks == TOK_OTHER {
        return scan_illegal_char(src, c);
    }
    lex_step_one(src, c);
    return Token { kind: ks, span: make_lex_span(c, start_pos, start_line, start_col) };
}

// A character goose allows only in strings and comments (`@`, `#`, `$`, a
// backquote or backslash, a byte that is no ASCII): one token, a UTF-8
// sequence whole, and an error.
fn scan_illegal_char(src: const u8[:], c: LexCursor&) -> Token {
    let start_pos = c.pos;
    let start_line = c.line;
    let start_col = c.col;
    let b = lex_byte_at(src, c.pos);
    if c.err_code == LEX_ERR_NONE {
        lex_set_err(c, LEX_ERR_ILLEGAL_CHAR, start_pos, start_line, start_col);
        c.err_byte = b;
    }
    lex_step_one(src, c);
    if b >= 0xC0 {
        for step in 3 {
            let nb = lex_byte_at(src, c.pos);
            guard c.pos < src.len && nb >= 0x80 && nb < 0xC0 else { break; }
            lex_step_one(src, c);
        }
    }
    return Token { kind: TOK_OTHER, span: make_lex_span(c, start_pos, start_line, start_col) };
}

fn scan_next_token(src: const u8[:], c: LexCursor&) -> Token {
    let b = lex_byte_at(src, c.pos);
    if is_ident_start(b) {
        return scan_ident_or_kw(src, c);
    }
    if is_digit_byte(b) {
        return scan_number(src, c);
    }
    if b == '"' {
        if at_raw_quotes(src, c.pos) {
            return scan_raw_string(src, c);
        }
        return scan_string(src, c);
    }
    if b == '\'' {
        return scan_char(src, c);
    }
    return scan_operator(src, c);
}

fn lex_err_msg(code: u8) -> const u8[:] {
    if code == LEX_ERR_UNTERM_COMMENT { return "unterminated block comment"; }
    if code == LEX_ERR_UNTERM_STR { return "unterminated string or character literal"; }
    if code == LEX_ERR_BAD_ESCAPE { return "invalid escape sequence"; }
    if code == LEX_ERR_BINARY_NUMBER { return "invalid numeric literal: Goose has no 0b binary literals"; }
    if code == LEX_ERR_NUMBER_RANGE { return "integer literal too large for 64 bits"; }
    if code == LEX_ERR_HEX_RANGE { return "hex literal too large for 64 bits"; }
    if code == LEX_ERR_CHAR_LEN { return "expected closing ' of character literal"; }
    if code == LEX_ERR_RAW_OPEN { return "a multi-line string's text starts on the line after its opening \"\"\""; }
    if code == LEX_ERR_RAW_CLOSE { return "only indentation may come before the closing \"\"\" of a multi-line string"; }
    if code == LEX_ERR_RAW_MARGIN { return "a line of a multi-line string must start with the indentation of its closing \"\"\""; }
    return "invalid numeric literal";
}

// "illegal character: '@'", or the byte's value where it is no printable
// ASCII.
fn append_illegal_char_msg(out: u8[>..]&, b: u8) {
    out.append("illegal character: ");
    if b > ' ' && b < 127 {
        out.push('\'');
        out.push(b);
        out.push('\'');
        return;
    }
    let hex: const u8[:] = "0123456789abcdef";
    out.append("byte 0x");
    out.push(hex[b >> 4]);
    out.push(hex[b & 15]);
}

fn flush_lex_err(db: CompilerDb&, c: LexCursor&) {
    if c.err_code == LEX_ERR_NONE { return; }
    let sp = Span {
        file_id: c.file_id,
        at:      add_i32(c.base_at, c.err_pos as i32),
        len:     0,
        line:    c.err_line,
        col:     c.err_col,
    };
    var msg: u8[>..] = [];
    if c.err_code == LEX_ERR_ILLEGAL_CHAR {
        append_illegal_char_msg(msg, c.err_byte);
    } else {
        msg.append(lex_err_msg(c.err_code));
    }
    record_diag(db, sp, msg[..]);
    c.err_code = LEX_ERR_NONE;
}

// A word goose reads as a keyword before a condition: `assert` in `const
// assert !c, "..."`, and goose master's `requires !c`.
fn starts_condition(db: const CompilerDb&, tok_start: i32, i: i32) -> bool {
    let w = text_of(db, db.tokens[i].span);
    if w == "requires" { return true; }
    return w == "assert" && i > tok_start && db.tokens[dec_i32(i)].kind == TOK_CONST;
}

// Whether goose reads token `i` as the end of an operand, which neither `!`
// nor `~` may follow, as both only start one: a name, a literal, `)` or `]`.
// Not `}` or `>`, which also end statements and type arguments.
fn ends_operand(db: const CompilerDb&, tok_start: i32, i: i32) -> bool {
    let k = db.tokens[i].kind;
    if k == TOK_NUMBER || k == TOK_FLOAT || k == TOK_STRING || k == TOK_RAW_STRING || k == TOK_CHAR { return true; }
    if k == TOK_TRUE || k == TOK_FALSE || k == TOK_NULL || k == TOK_SELF { return true; }
    if k == TOK_RPAREN || k == TOK_RBRACKET { return true; }
    return k == TOK_IDENT && !starts_condition(db, tok_start, i);
}

// `a ~= b`, `x !y`: a `!` or `~` after an operand, where goose expects an
// operator or the end of the statement (goose_spec.md Appendix D).
fn check_prefix_operators(db: CompilerDb&, tok_start: i32) {
    let tok_end = db.tokens.len as i32;
    for step in sub_i32(tok_end, inc_i32(tok_start)) {
        let i = add_i32(inc_i32(tok_start), step);
        let t = db.tokens[i];
        if (t.kind == TOK_TILDE || t.kind == TOK_BANG) && ends_operand(db, tok_start, dec_i32(i)) {
            let msg = if t.kind == TOK_TILDE { "';' expected after expression, found '~'" } else { "';' expected after expression, found '!'" };
            record_diag(db, t.span, msg);
        }
    }
}

fn tokenize_file(db: CompilerDb&, file_id: i32) -> bool {
    guard file_id >= 0 && file_id < db.files.len else { return false; }
    let text_start = db.files[file_id].text_start;
    let text_len = db.files[file_id].text_len;
    let src = text_of(db, Span { file_id: file_id, at: text_start, len: text_len, line: 1, col: 1 });
    let tok_start = db.tokens.len as i32;
    db.files[file_id].tok_start = tok_start;

    var c = LexCursor { file_id: file_id, base_at: text_start, pos: 0, line: 1, col: 1 };
    if src.len >= 3 && src[0] == 0xEF && src[1] == 0xBB && src[2] == 0xBF {
        c.pos = 3;
    }
    let max_steps = inc_i64(src.len);
    for step in max_steps {
        skip_ws_and_comments(src, c);
        flush_lex_err(db, c);
        if c.pos >= src.len {
            break;
        }
        let tok = scan_next_token(src, c);
        flush_lex_err(db, c);
        db.tokens.push(tok);
    }
    db.files[file_id].tok_count = sub_i32(db.tokens.len as i32, tok_start);
    check_prefix_operators(db, tok_start);
    return true;
}
