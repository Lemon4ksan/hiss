-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Formal proofs over `HissAnserProofs.Gen.Policy` (translated from anser/dom/policy.goose).
import Std.Tactic.BVDecide
import HissAnserProofs.Gen.Policy

namespace HissAnserProofs.PolicyProps

open Hiss
open HissAnserProofs.Gen.Policy

-- Ground-truth checks matching anser's `--allow-host` validation rules.
#guard policy_validate_host_pattern #[101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109] == .ok true -- "example.com"
#guard policy_validate_host_pattern #[42, 46, 101, 120, 46, 99, 111, 109] == .ok true -- "*.ex.com"
#guard policy_validate_host_pattern #[] == .ok false
#guard policy_validate_host_pattern #[42] == .ok false -- "*"
#guard policy_validate_host_pattern #[42, 97, 46, 99, 111, 109] == .ok false -- "*a.com"
#guard policy_validate_host_pattern #[46, 97, 46, 99, 111, 109] == .ok false -- ".a.com"
#guard policy_validate_host_pattern #[97, 46, 99, 111, 109, 46] == .ok false -- "a.com."
#guard policy_validate_host_pattern #[97, 46, 46, 99, 111, 109] == .ok false -- "a..com"
#guard policy_validate_host_pattern #[91, 58, 58, 49, 93] == .ok true -- "[::1]"
#guard policy_validate_host_pattern #[91, 97, 98, 99, 93] == .ok false -- "[abc]"
#guard policy_validate_host_pattern #[42, 46, 91, 58, 58, 49, 93] == .ok false -- "*.[::1]"

theorem policy_validate_host_empty :
    policy_validate_host_pattern #[] = .ok false := by
  decide

theorem policy_validate_host_too_long (pat : Array UInt8)
    (h : pat.size > 255) (hsz : pat.size < 2 ^ 63) :
    policy_validate_host_pattern pat = .ok false := by
  unfold policy_validate_host_pattern Hiss.len
  have hcond : ¬ (Int64.ofNat pat.size > 0 && Int64.ofNat pat.size <= 255) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    intro ⟨_, hle⟩
    rw [Int64.le_iff_toInt_le, int64_toInt_ofNat_lt hsz] at hle
    have h255 : (255 : Int64).toInt = 255 := by decide
    rw [h255] at hle
    omega
  simp [hcond, pure, Except.pure]

theorem policy_valid_domain_is_valid_host (b : UInt8) :
    policy_is_valid_domain_byte b = true → policy_is_valid_host_byte b = true := by
  simp only [policy_is_valid_domain_byte, policy_is_valid_host_byte, Id.run, Pure.pure, pure]
  bv_decide

theorem policy_rejects_bare_wildcard :
    policy_validate_host_pattern #[42] = .ok false := by
  decide

theorem policy_rejects_dotless_wildcard (c : UInt8) (hc : c ≠ 46) :
    policy_validate_host_pattern #[42, c, 97] = .ok false := by
  have hc' : (c == 46) = false := beq_false_of_ne hc
  simp [policy_validate_host_pattern, Hiss.len, Hiss.get, hc', pure, Except.pure, bind, Except.bind]

end HissAnserProofs.PolicyProps
