-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten checks over `HissTests.Gen.TerminatingLoops`: `#guard`s of
-- what `goose run` prints for tests/fixtures/terminating_loops.goose, and
-- proofs that look inside the loops and recursive functions hiss now writes
-- as terminating definitions: a counted `while` written as a recursion,
-- through its equation and induction principle; one written as a `for`
-- over its trips, through `Hiss.forIn_range_inv`; two recursive functions,
-- through theirs. Before, the functions were `partial def`s, opaque to
-- Lean's kernel.
import HissTests.Gen.TerminatingLoops

namespace HissTests.TerminatingLoopsProps

open Hiss
open HissTests.Gen.TerminatingLoops

private def bytes (s : String) : Array UInt8 := s.toUTF8.data

-- Counted ranges, a `for` over their trips (goose run: `ranges 45 10 6 750 39`).
#guard sum_to 10 == 45 && count_down 5 == 10 && down_to_zero 3 == 6 && up_to 248 == 750
#guard field_bound { n := 3, total := 12 } == 39

-- Counted loops written as a recursion (goose run: `recursions 1 -1 2 25 140
-- 203 5 4 15 2196 4 65000`).
#guard index_of (bytes "goose") 111 == .ok 1 && index_of (bytes "goose") 120 == .ok (-1)
#guard run_len #[7, 7, 3] 7 == .ok 2 && odd_sum 10 == .ok 25 && squares_to 10 == 140
#guard pair_sum #[1, 2, 3, 4] 7 == .ok 203 && first_big #[1, 5, 9] 4 == 5 && fill_len 4 == 4
#guard acc 5 == 15 && capped 240 == 2196 && right 5 == 4 && two 5 == 65000

-- A variable written before the loop, a named constant as the bound, a
-- `return` from a function with no result, with a reference parameter
-- (goose run: `captured 1 2 56098 14100 205 499`).
#guard first_over #[5, 15, 25] 3 == .ok 1 && first_over #[5, 15, 25] 9 == .ok 2
#guard to_limit 90 == 56098 && to_limit 98 == 14100 && stop_at #[1, 2] 2 == .ok ()
#guard fill_count 6 == .ok 205 && fill_count 9 == .ok 499

-- Left as they were (goose run: `left 51005 7 3 2`).
#guard left_as_is 9 == 51005 && gcd_loop 21 14 == .ok 7 && call_bound 7 == .ok 3 && sign_bytes 300 == 2

-- Recursive functions (goose run: `functions 120 6 6 5 10 3 15 10 8 2 55 12`).
#guard fact 5 == 120 && gcd 12 18 == .ok 6 && gcd_signed (-12) 18 == .ok 6 && depth 5 == 5
#guard tri 4 == 10 && both_pos 3 1 == 3 && guarded 4 == 15 && in_range 4 == 10
#guard doubling 2 == 8 && not_recursive 1 == 2 && fib 10 == 55 && joined 7 == 12

-- Loops that stop at the end of a slice or do not start, a remainder by a
-- negative number, a bound reached by a `break` (goose run: `edges -1 2 5
-- 1 7 0 0 0 0`).
#guard index_of #[] 1 == .ok (-1) && run_len #[7, 7] 7 == .ok 2 && gcd 5 0 == .ok 5
#guard gcd_signed 7 (-2) == .ok 1 && fill_len 9 == 7 && capped 251 == 0
#guard sum_to (-3) == 0 && count_down 0 == 0 && down_to_zero (-1) == 0

-- ---------------------------------------------------------------------------
-- index_of: a counted `while` with a `return`, written as a `let rec`
-- (`index_of._loop0`). Its equation is one iteration, and its induction
-- principle follows the loop's measure, `Hiss.trips i (Hiss.len xs)`.
-- ---------------------------------------------------------------------------

/-- What `Hiss.get` gave is the element. -/
theorem get_ok {α : Type} {a : Array α} {i : Int64} {c : α} (h : Hiss.get a i = .ok c) :
    a[i.toInt.toNat]? = some c := by
  unfold Hiss.get at h
  split at h
  · split at h
    · rename_i h2
      simp only [Except.ok.injEq] at h
      rw [← h]
      exact Array.getElem?_eq_getElem h2
    · cases h
  · cases h

/-- What the loop gives back as found is `b`. -/
theorem loop_finds (xs : Array UInt8) (b : UInt8) :
    ∀ i r i', index_of._loop0 xs b i = .ok (r, i') → ∀ k, r = some k → xs[k.toInt.toNat]? = some b := by
  intro i
  induction i using index_of._loop0.induct xs with
  | case1 x i hlt ih =>
    intro r i' h k hk
    have hlt' : x < len xs := hlt
    rw [index_of._loop0.eq_1] at h
    dsimp only at h ih
    rw [ite_eq_left hlt'] at h
    cases hg : Hiss.get xs x with
    | error e => rw [hg] at h; cases h
    | ok c =>
      rw [hg] at h
      dsimp only [bind, Except.bind] at h
      by_cases hc : (c == b) = true
      · rw [ite_eq_left hc] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hk
        rw [get_ok hg]
        simpa using hc
      · rw [ite_eq_right hc] at h
        exact ih r i' h k hk
  | case2 x i hge =>
    intro r i' h k hk
    have hge' : ¬x < len xs := hge
    rw [index_of._loop0.eq_1] at h
    dsimp only at h
    rw [ite_eq_right hge'] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hk

/-- `index_of` gives `-1` or an index of `b`. -/
theorem index_of_finds (xs : Array UInt8) (b : UInt8) (k : Int64) (h : index_of xs b = .ok k) :
    k = -1 ∨ xs[k.toInt.toNat]? = some b := by
  unfold index_of at h
  dsimp only at h
  cases hl : index_of._loop0 xs b 0 with
  | error e => rw [hl] at h; cases h
  | ok p =>
    obtain ⟨r, i'⟩ := p
    rw [hl] at h
    dsimp only [bind, Except.bind] at h
    cases r with
    | none =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | some v =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact Or.inr (loop_finds xs b 0 (some v) i' hl v rfl)

-- ---------------------------------------------------------------------------
-- count_down: a counted range, a `for` over its `Hiss.trips 0 k` trips.
-- ---------------------------------------------------------------------------

/-- The loop runs `n` times, adding 2 each time. -/
theorem count_down_eq (n : UInt32) : count_down n = 2 * n := by
  unfold count_down
  dsimp only
  have h := Hiss.forIn_range_inv (trips 0 n) (n, (0 : UInt32))
    (fun t s => s.1 = n - UInt32.ofNat t ∧ s.2 = 2 * UInt32.ofNat t)
    (fun _ s => pure (ForInStep.yield (s.1 - 1, s.2 + 2)))
    (by simp)
    (by
      intro t s _ ⟨h1, h2⟩
      refine ⟨(s.1 - 1, s.2 + 2), rfl, ?_⟩
      constructor
      · rw [h1]; simp only [UInt32.ofNat_add]; grind
      · rw [h2]; simp only [UInt32.ofNat_add]; grind)
  have hn : UInt32.ofNat (trips 0 n) = n := by simp [Hiss.trips]
  rw [hn] at h
  exact h.2

-- ---------------------------------------------------------------------------
-- Recursive functions with `termination_by`: their equations and induction.
-- ---------------------------------------------------------------------------

/-- `guarded` counts its argument down to zero by `guard n != 0`. -/
theorem guarded_eq (n : UInt16) : guarded n = 2 * n + 7 := by
  induction n using guarded.induct with
  | case1 x ih =>
    rw [guarded.eq_1]
    by_cases hx : x = 0
    · subst hx; rfl
    · have h : ¬(!x != 0) = true := by simpa using hx
      rw [ite_eq_right h]
      simp only [Id.run, pure]
      rw [ih h]
      grind

/-- `gcd` never divides by zero: the remainder it recurses on is taken by a
`b` other than zero. -/
theorem gcd_ok (a b : UInt64) : ∃ g, gcd a b = .ok g := by
  induction a, b using gcd.induct with
  | case1 a b hb =>
    rw [gcd.eq_1, ite_eq_left hb]
    exact ⟨a, rfl⟩
  | case2 a b hb ih =>
    rw [gcd.eq_1, ite_eq_right hb]
    cases he : Hiss.emod a b with
    | error e =>
      have hb' : b.toNat ≠ 0 := by intro h; apply hb; simp [← UInt64.toNat_inj, h]
      simp [Hiss.emod, hb'] at he
    | ok r =>
      obtain ⟨g, hg⟩ := ih r he
      exact ⟨g, by simp [bind, Except.bind, hg]⟩

end HissTests.TerminatingLoopsProps
