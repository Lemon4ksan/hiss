-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Runs `HissTests.Gen.IoCalls`, translated with `--io`, against what goose run prints.
import HissTests.Gen.IoCalls

namespace HissTests.IoCallsProps

open HissTests.Gen.IoCalls

/-- What an action prints to stdout, and its result. -/
def captured {α : Type} (act : IO α) : IO (α × String) := do
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let r ← IO.withStdout (IO.FS.Stream.ofBuffer buf) act
  return (r, String.fromUTF8! (← buf.get).data)

def expectPrints {α : Type} [BEq α] [ToString α] (what : String) (act : IO α) (val : α) (out : String) :
    IO Unit := do
  let (r, got) ← captured act
  unless r == val && got == out do
    throw (IO.userError s!"{what}: {r} and {got.quote}, expected {val} and {out.quote}")

-- goose run prints these lines: `print`, `format` and `str` render integers, bools and bytes as
-- Goose does, and `twice`, which only calls a function that prints, runs in IO too.
#eval expectPrints "twice 3" (twice 3) 14 "n = 3, ok = true, c = 97\n3! \nn = 4, ok = true, c = 97\n4! \n"
#eval expectPrints "main" HissTests.Gen.IoCalls.main ()
  "n = 3, ok = true, c = 97\n3! \nn = 4, ok = true, c = 97\n4! \n<14> true -5 200\n"
#guard label #[] 14 == #[60, 49, 52, 62]

end HissTests.IoCallsProps
