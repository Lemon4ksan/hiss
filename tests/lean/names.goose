// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: pattern_binder_primed_ok
// CHECK: match_binder_not_written_ok
// CHECK: param_id_primed_ok
// CHECK: param_types_primed_ok
// CHECK: fn_pure_primed_ok
// CHECK: const_unit_primed_ok
// CHECK: field_int64_primed_ok
// CHECK: field_names_kept_ok
// CHECK: struct_repr_primed_ok
// CHECK: temp_match_primed_ok
// CHECK: temp_call_primed_ok
// CHECK: io_names_primed_ok
// CHECK: plain_names_kept_ok

import std;
import hiss from "../..";

fn has_sub(s: const u8[:], sub: const u8[:]) -> bool {
    guard sub.len <= s.len else { return false; }
    for i in s.len {
        let tail = s[i..];
        guard sub.len <= tail.len else { return false; }
        if tail[..sub.len] == sub {
            return true;
        }
    }
    return false;
}

fn check_emit_opts(src: const u8[:], needle: const u8[:], label: const u8[:], allow_io: bool) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    var opts = hiss::default_emit_options();
    opts.allow_io = allow_io;
    let clean = hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
    if !clean {
        print(label, " skipped unexpectedly\n", diags[..], "\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
}

fn check_emit(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    check_emit_opts(src, needle, label, false);
}

fn main() {
    // A pattern binder Lean would read as Hiss.max or Max.max, or as Option.none.
    check_emit(
        "fn pair(n: i64) -> i64, bool { return n * 2, n > 0; } fn f(n: i64) -> i64 { let max, ok = pair(n); let none, b = pair(max); if ok && b { return none; } return 0; }",
        "  let (max', ok) := pair n\n  let (none', b) := pair max'\n  if ok && b then\n    return none'",
        "pattern_binder_primed_ok",
    );
    // An unused payload binder is not written (`Shape.Circle ..`), so it
    // takes no Lean name; an arm that uses one is skipped.
    check_emit(
        "enum Shape { Circle { r: i64 }, Dot } fn f(s: Shape) -> i64 { match s { Circle some => { return 1; }, Dot => { return 2; }, } }",
        "  | Shape.Circle .. =>",
        "match_binder_not_written_ok",
    );
    // Names hiss's output uses: `Id.run`, `Array UInt8`, `Int64` after a parameter of the name.
    check_emit(
        "fn f(Id: i64) -> i64 { return Id + 1; }",
        "def f (Id' : Int64) : Int64 := Id.run do\n  return Id' + 1",
        "param_id_primed_ok",
    );
    check_emit(
        "fn f(Array: i64, UInt8: i64, Int64: i64, s: const u8[:]) -> i64 { return Array + UInt8 + Int64 + s.len; }",
        "def f (Array' : Int64) (UInt8' : Int64) (Int64' : Int64) (s : Array UInt8) : Int64 := Id.run do",
        "param_types_primed_ok",
    );
    // Declarations named so would hide `pure ()` and `Unit` from the rest of the module.
    check_emit(
        "fn pure(x: i64) -> i64 { return x + 1; } fn g(b: u8[>..]&, x: i64) { if pure(x) > 2 { b.push(1); } }",
        "def pure' (x : Int64) : Int64 := Id.run do\n  return x + 1\n\ndef g (b : Array UInt8) (x : Int64) : Array UInt8 := Id.run do\n  let mut b := b\n  if (pure' x) > 2 then",
        "fn_pure_primed_ok",
    );
    check_emit(
        "let Unit: i64 = 5; fn g(x: i64) -> i64 { return Unit + x; }",
        "def Unit' : Int64 := 5\n\ndef g (x : Int64) : Int64 := Id.run do\n  return Unit' + x",
        "const_unit_primed_ok",
    );
    // A field would hide the type of the fields after it.
    check_emit(
        "struct S { Int64: i64, b: i64 = 3 } fn f(s: S) -> i64 { return s.Int64 + s.b; }",
        "structure S where\n  Int64' : Int64\n  b : Int64 := 3\n  deriving DecidableEq, Repr, Inhabited\n\ndef f (s : S) : Int64 := Id.run do\n  return s.Int64' + s.b",
        "field_int64_primed_ok",
    );
    // Fields named as other names of hiss's output, or Lean's, are not: a field is no local.
    check_emit(
        "struct S { id: i64, max: i64, pure: i64 } fn f(s: S) -> i64 { return s.id + s.max + s.pure; }",
        "structure S where\n  id : Int64\n  max : Int64\n  pure : Int64\n",
        "field_names_kept_ok",
    );
    check_emit(
        "struct Repr { a: i64 } fn f(r: Repr) -> i64 { return r.a; }",
        "structure Repr' where\n  a : Int64\n  deriving DecidableEq, Repr, Inhabited\n\ndef f (r : Repr') : Int64",
        "struct_repr_primed_ok",
    );
    // Locals named as hiss's temporaries keep their values beside the ones it binds.
    check_emit(
        "fn f(x: i64) -> i64 { let _m: i64 = 7; let r = match x + 1 { 1 => _m, _ => 0 }; return r; }",
        "  let _m' : Int64 := 7\n  let r := (let _m := x + 1; if (_m == 1) then _m' else 0)",
        "temp_match_primed_ok",
    );
    check_emit(
        "fn pair(n: i64) -> i64, bool { return n * 2, n > 0; } fn f(x: i64) -> i64 { var _h0: i64 = 1; var ok = false; _h0, ok = pair(x); return _h0; }",
        "  let (_h0, _h1) := pair x\n  _h0' := _h0\n  ok := _h1\n  return _h0'",
        "temp_call_primed_ok",
    );
    // `--io` output uses IO, toString and _ioFmtBytes.
    check_emit_opts(
        "fn show(toString: i64, IO: i64) { print(toString + IO); }",
        "def «show» (toString' : Int64) (IO' : Int64) : IO Unit := do\n  let _ioRes ← (show ExceptT Abort IO Unit from do\n    IO.println ((toString (toString' + IO')))",
        "io_names_primed_ok",
        true,
    );
    // Other names, Lean's included, are written as they are.
    check_emit(
        "fn f(id2: i64, Nat: i64, List: i64, x: i64) -> i64 { return id2 + Nat + List + x; }",
        "def f (id2 : Int64) (Nat : Int64) (List : Int64) (x : Int64) : Int64 := Id.run do",
        "plain_names_kept_ok",
    );
}
