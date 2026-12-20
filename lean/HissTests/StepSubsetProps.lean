-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks and theorems over `HissTests.Gen.StepSubset`.
import HissTests.Gen.StepSubset

namespace HissTests.StepSubsetProps

open HissTests.Gen.StepSubset

-- Ground-truth `#guard` checks matching `goose build -O2` output of `tests/fixtures/step_subset.goose`.
#guard sub_bytes #[10, 20, 30, 40] 1 3 == .ok #[20, 30]
#guard sub_bytes #[10, 20, 30] 2 1 == .error .outOfBounds
#guard take_prefix #[10, 20, 30, 40] 2 0 == .ok (#[10, 20], true, 2)
#guard take_prefix #[10, 20] 3 0 == .ok (#[], false, 0)
#guard sum_i32 #[2, 7, 3, 9] == 25
#guard first_gt #[2, 7, 3, 9] 5 == (1, 7)
#guard sub_i32 #[2, 7, 3, 9] 1 3 == .ok #[7, 3]
#guard find_item_val #[{ key := 1, val := 11 }, { key := 9, val := 42 }] 9 == 42
#guard make_counter 5 2 == { total := 7, steps := 3, ok := true }
#guard run_steps 3 true == .ok { total := 14, steps := 4, ok := true }
#guard div_counter { total := 10, steps := 2, ok := true } 2 == .ok (5, { total := 5, steps := 2, ok := true })
#guard div_counter { total := 10, steps := 2, ok := true } 0 == .error .divByZero
#guard step_counter { total := 1, steps := 0, ok := true } 2 0 ==
  .ok (3, false, { total := 3, steps := 1, ok := false })

theorem sub_bytes_in_bounds (data : Array UInt8) (lo hi : Int64)
    (h1 : 0 ≤ lo.toInt) (h2 : lo.toInt ≤ hi.toInt) (h3 : hi.toInt.toNat ≤ data.size) :
    sub_bytes data lo hi = .ok (data.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sub_bytes
  rw [Hiss.slice_of_bounds data lo hi h1 h2 h3]

theorem sub_i32_in_bounds (xs : Array Int32) (lo hi : Int64)
    (h1 : 0 ≤ lo.toInt) (h2 : lo.toInt ≤ hi.toInt) (h3 : hi.toInt.toNat ≤ xs.size) :
    sub_i32 xs lo hi = .ok (xs.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sub_i32
  rw [Hiss.slice_of_bounds xs lo hi h1 h2 h3]

theorem take_prefix_guard_preserves_pos (data : Array UInt8) (n pos : Int64)
    (hbad : (pos < 0 ∨ n < 0) ∨ Hiss.len data - pos < n) :
    take_prefix data n pos = .ok (#[], false, pos) := by
  unfold take_prefix
  simp [hbad]
  rfl

theorem div_counter_zero (c : Counter) :
    div_counter c 0 = .error .divByZero := by
  simp [div_counter]
  rfl

theorem step_counter_zero_div_sets_not_ok (c : Counter) (delta : Int32) :
    step_counter c delta 0 =
      .ok (c.total + delta, false, { total := c.total + delta, steps := c.steps + 1, ok := false }) := by
  simp [step_counter]
  rfl

theorem make_counter_fields (base : Int32) (extra : UInt8) :
    make_counter base extra =
      { total := base + 2, steps := (Hiss.cast extra : UInt16) + 1, ok := true } := by
  simp [make_counter]

end HissTests.StepSubsetProps
