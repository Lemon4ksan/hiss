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

private theorem int64_toInt_lt (p : Int64) : p.toInt < 2 ^ 63 := by
  have h := BitVec.toInt_lt (x := p.toBitVec)
  simpa only [Int64.toInt, Nat.reduceSub] using h

private theorem int64_sub_one_toInt (p : Int64) (hlo : 0 < p.toInt) :
    (p - 1).toInt = p.toInt - 1 := by
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.toInt_sub, h1]
  unfold Int.bmod
  have hhi : p.toInt < 2 ^ 63 := int64_toInt_lt p
  have hmod : (p.toInt - 1) % (Int64.size : Int) = p.toInt - 1 :=
    Int.emod_eq_of_lt (by omega) (by change p.toInt - 1 < 2 ^ 64; omega)
  dsimp only
  rw [hmod]
  have hhalf : p.toInt - 1 < (Int64.size + 1) / 2 := by
    change p.toInt - 1 < (2 ^ 64 + 1) / 2; omega
  split <;> omega

-- Character-class bounds for host and domain bytes.
theorem policy_is_valid_domain_byte_ascii (b : UInt8)
    (h : policy_is_valid_domain_byte b = true) : b < 128 := by
  simp only [policy_is_valid_domain_byte, Id.run, pure, Pure.pure] at h
  bv_decide

theorem policy_is_valid_host_byte_ascii (b : UInt8)
    (h : policy_is_valid_host_byte b = true) : b < 128 := by
  simp only [policy_is_valid_host_byte, Id.run, pure, Pure.pure] at h
  bv_decide

theorem policy_is_valid_host_byte_diff (b : UInt8) :
    policy_is_valid_host_byte b =
      (((policy_is_valid_domain_byte b || (b == 58)) || (b == 91)) || (b == 93)) := by
  simp only [policy_is_valid_host_byte, policy_is_valid_domain_byte, Id.run, pure, Pure.pure]

theorem policy_is_valid_host_byte_no_wildcard :
    policy_is_valid_host_byte 42 = false := by
  decide

theorem policy_is_valid_domain_byte_no_ipv6_punct :
    policy_is_valid_domain_byte 58 = false ∧
    policy_is_valid_domain_byte 91 = false ∧
    policy_is_valid_domain_byte 93 = false := by
  decide

def isHexByte (b : UInt8) : Bool :=
  (((b >= 48) && (b <= 57)) || ((b >= 97) && (b <= 102))) || ((b >= 65) && (b <= 70))

private theorem int64_add_ofNat_toInt (p : Int64) (k : Nat)
    (hlo : 0 ≤ p.toInt) (hhi : p.toInt + k < 2 ^ 63) :
    (p + Int64.ofNat k).toInt = p.toInt + k := by
  have hk_to : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat_lt (by omega)
  rw [Int64.toInt_add, hk_to]
  unfold Int.bmod
  have hmod : (p.toInt + k) % (Int64.size : Int) = p.toInt + k :=
    Int.emod_eq_of_lt (by omega) (by change p.toInt + k < 2 ^ 64; omega)
  dsimp only
  rw [hmod]
  have hhalf : p.toInt + k < (Int64.size + 1) / 2 := by
    change p.toInt + k < (2 ^ 64 + 1) / 2; omega
  split <;> omega

-- Loop characterization helpers for `policy_validate_ipv6_pattern` and `policy_validate_host_pattern`.
private theorem ipv6_loop_spec (xs : List Nat) (saw : Bool)
    (f : Nat → Res UInt8) (g : Nat → UInt8)
    (hf : ∀ k ∈ xs, f k = .ok (g k)) :
    ForIn.forIn xs ((none : Option Bool), saw)
      (fun k r => do
        let b ← f k
        if b == 58 then
          pure (ForInStep.yield (none, true))
        else if !(isHexByte b) then
          pure (ForInStep.done (some false, r.snd))
        else
          pure (ForInStep.yield (none, r.snd))) =
    .ok (if xs.all (fun k => (g k == 58) || isHexByte (g k))
         then (none, saw || xs.any (fun k => g k == 58))
         else (some false, saw || (xs.takeWhile (fun k => (g k == 58) || isHexByte (g k))).any (fun k => g k == 58))) := by
  induction xs generalizing saw with
  | nil => simp [pure, Except.pure]
  | cons k rest ih =>
    rw [List.forIn_cons, hf k (by simp)]
    simp only [bind, Except.bind, pure, Except.pure]
    by_cases hcolon : (g k == 58) = true
    · simp only [hcolon, ↓reduceIte]
      have hrec := ih true (fun y hy => hf y (by simp [hy]))
      simp only [bind, Except.bind, pure, Except.pure] at hrec
      rw [hrec]
      simp [hcolon, Bool.true_or]
    · simp only [hcolon, Bool.false_eq_true, ↓reduceIte]
      by_cases hhex : isHexByte (g k) = true
      · simp only [hhex, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih saw (fun y hy => hf y (by simp [hy]))
        simp only [bind, Except.bind, pure, Except.pure] at hrec
        rw [hrec]
        simp [hcolon, hhex]
      · simp [hhex, hcolon]

theorem policy_validate_ipv6_too_short (pat : Array UInt8)
    (h : pat.size < 4) :
    policy_validate_ipv6_pattern pat = .ok false := by
  have hlen : (Hiss.len pat).toInt = (pat.size : Int) := int64_toInt_ofNat_lt (by omega)
  have hlt : ¬ (Hiss.len pat >= 4) := by
    intro hh
    have := Int64.le_iff_toInt_le.mp hh
    have h4 : (4 : Int64).toInt = 4 := by decide
    omega
  unfold policy_validate_ipv6_pattern
  simp [hlt, pure, Except.pure]

theorem policy_validate_ipv6_spec (pat : Array UInt8) (hsz : pat.size < 2 ^ 63) :
    policy_validate_ipv6_pattern pat = .ok true ↔
      ∃ (hge : 4 ≤ pat.size),
        pat[0]'(by omega) = 91 ∧
        pat[pat.size - 1]'(by omega) = 93 ∧
        (∀ (i : Nat) (hi1 : 1 ≤ i) (hi2 : i < pat.size - 1),
          pat[i]'(by omega) = 58 ∨ isHexByte (pat[i]'(by omega)) = true) ∧
        (∃ (i : Nat) (hi1 : 1 ≤ i) (hi2 : i < pat.size - 1),
          pat[i]'(by omega) = 58) := by
  by_cases hge : 4 ≤ pat.size
  · have hlen : (Hiss.len pat).toInt = (pat.size : Int) := int64_toInt_ofNat_lt hsz
    have hge_i : Hiss.len pat >= 4 := by
      change (4 : Int64) ≤ Hiss.len pat
      exact Int64.le_iff_toInt_le.mpr (by rw [show (4 : Int64).toInt = 4 by decide]; omega)
    have hlast_to : (Hiss.len pat - 1).toInt = (pat.size : Int) - 1 := by
      rw [int64_sub_one_toInt (Hiss.len pat) (by omega), hlen]
    have h0_to : (0 : Int64).toInt = 0 := by decide
    have h1_to : (1 : Int64).toInt = 1 := by decide
    unfold policy_validate_ipv6_pattern
    simp only [hge_i, ↓reduceIte]
    rw [Hiss.get_of_bounds pat 0 (by omega) (by omega)]
    simp only [bind, Except.bind, pure, Except.pure]
    by_cases hopen : pat[0]'(by omega) = 91
    · simp only [show (pat[(0 : Int64).toInt.toNat]'(by omega) == 91) = true by
        simpa [h0_to] using beq_iff_eq.mpr hopen, ↓reduceIte]
      rw [Hiss.get_of_bounds pat (Hiss.len pat - 1) (by omega) (by omega)]
      simp only [bind, Except.bind, pure, Except.pure]
      have hlast_idx : (Hiss.len pat - 1).toInt.toNat = pat.size - 1 := by omega
      have hget_last : pat[(Hiss.len pat - 1).toInt.toNat]'(by omega) = pat[pat.size - 1]'(by omega) := by
        congr 1
      by_cases hclose : pat[pat.size - 1]'(by omega) = 93
      · simp only [hget_last, hclose, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrc : Hiss.rangeCount 1 (Hiss.len pat - 1) = pat.size - 2 := by
          unfold Hiss.rangeCount; rw [h1_to, hlast_to]; split <;> omega
        rw [hrc]
        let f : Nat → Res UInt8 := fun k => Hiss.get pat (1 + Int64.ofNat k)
        let g : Nat → UInt8 := fun k => if hk : 1 + k < pat.size then pat[1 + k] else 0
        have hf : ∀ k ∈ List.range' 0 (pat.size - 2), f k = .ok (g k) := by
          intro k hk
          rw [List.mem_range'] at hk
          have hk_lt : 1 + k < pat.size := by omega
          have hk_to : (1 + Int64.ofNat k).toInt = 1 + (k : Int) := by
            have := int64_add_ofNat_toInt 1 k (by decide) (by rw [h1_to]; omega)
            rwa [h1_to] at this
          dsimp only [f, g]
          rw [Hiss.get_of_bounds pat (1 + Int64.ofNat k) (by omega) (by omega)]
          have hidx : (1 + Int64.ofNat k).toInt.toNat = 1 + k := by omega
          simp only [hk_lt, ↓reduceDIte]
          congr 2
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        simp only [Std.Legacy.Range.start, Std.Legacy.Range.size, Std.Legacy.Range.step,
          Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
        have hloop := ipv6_loop_spec (List.range' 0 (pat.size - 2)) false f g hf
        have hbody_eq :
            (fun (k : Nat) (r : Option Bool × Bool) =>
              (do
                let i : Int64 := 1 + Int64.ofNat k
                let b ← Hiss.get pat i
                let hex := (((b >= 48) && (b <= 57)) || ((b >= 97) && (b <= 102))) || ((b >= 65) && (b <= 70))
                if b == 58 then
                  pure (ForInStep.yield (none, true))
                else if !hex then
                  pure (ForInStep.done (some false, r.snd))
                else
                  pure (ForInStep.yield (none, r.snd)) : Res (ForInStep (Option Bool × Bool)))) =
            (fun k r => do
              let b ← f k
              if b == 58 then
                pure (ForInStep.yield (none, true))
              else if !(isHexByte b) then
                pure (ForInStep.done (some false, r.snd))
              else
                pure (ForInStep.yield (none, r.snd))) := by
          funext k r
          dsimp only [f]
          cases Hiss.get pat (1 + Int64.ofNat k) with
          | error e => rfl
          | ok b => rfl
        have hloop' :
            ForIn.forIn (List.range' 0 (pat.size - 2)) ((none : Option Bool), false)
              (fun (k : Nat) (r : Option Bool × Bool) =>
                (do
                  let i : Int64 := 1 + Int64.ofNat k
                  let b ← Hiss.get pat i
                  let hex := (((b >= 48) && (b <= 57)) || ((b >= 97) && (b <= 102))) || ((b >= 65) && (b <= 70))
                  if b == 58 then
                    pure (ForInStep.yield (none, true))
                  else if !hex then
                    pure (ForInStep.done (some false, r.snd))
                  else
                    pure (ForInStep.yield (none, r.snd)) : Res (ForInStep (Option Bool × Bool)))) =
            .ok (if (List.range' 0 (pat.size - 2)).all (fun k => (g k == 58) || isHexByte (g k))
                 then (none, false || (List.range' 0 (pat.size - 2)).any (fun k => g k == 58))
                 else (some false, false || ((List.range' 0 (pat.size - 2)).takeWhile (fun k => (g k == 58) || isHexByte (g k))).any (fun k => g k == 58))) := by
          rw [hbody_eq]; exact hloop
        have hcongr_none : ∀ (xs : List Nat) (saw : Bool),
            ForIn.forIn xs ((none : Option Bool), saw)
              (fun (k : Nat) (r : Option Bool × Bool) =>
                (do
                  let i : Int64 := 1 + Int64.ofNat k
                  let b ← Hiss.get pat i
                  let hex := (((b >= 48) && (b <= 57)) || ((b >= 97) && (b <= 102))) || ((b >= 65) && (b <= 70))
                  if b == 58 then
                    pure (ForInStep.yield (r.fst, true))
                  else if !hex then
                    pure (ForInStep.done (some false, r.snd))
                  else
                    pure (ForInStep.yield r) : Res (ForInStep (Option Bool × Bool)))) =
            ForIn.forIn xs ((none : Option Bool), saw)
              (fun (k : Nat) (r : Option Bool × Bool) =>
                (do
                  let i : Int64 := 1 + Int64.ofNat k
                  let b ← Hiss.get pat i
                  let hex := (((b >= 48) && (b <= 57)) || ((b >= 97) && (b <= 102))) || ((b >= 65) && (b <= 70))
                  if b == 58 then
                    pure (ForInStep.yield (none, true))
                  else if !hex then
                    pure (ForInStep.done (some false, r.snd))
                  else
                    pure (ForInStep.yield (none, r.snd)) : Res (ForInStep (Option Bool × Bool)))) := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons k rest ih_c =>
            intro saw
            rw [List.forIn_cons, List.forIn_cons]
            cases hget : Hiss.get pat (1 + Int64.ofNat k) with
            | error e => simp [hget, bind, Except.bind, pure, Except.pure]
            | ok b =>
              simp only [hget, bind, Except.bind, pure, Except.pure]
              by_cases hc : (b == 58) = true
              · simp only [hc, ↓reduceIte]; exact ih_c true
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                by_cases hh : isHexByte b = true
                · have hh' : ((((b >= 48) && (b <= 57)) || ((b >= 97) && (b <= 102))) || ((b >= 65) && (b <= 70))) = true := hh
                  simp only [hh', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact ih_c saw
                · have hh' : ((((b >= 48) && (b <= 57)) || ((b >= 97) && (b <= 102))) || ((b >= 65) && (b <= 70))) = false :=
                    Bool.eq_false_iff.mpr hh
                  simp only [hh', Bool.not_false, ↓reduceIte]
        have hcongr_eq := hcongr_none (List.range' 0 (pat.size - 2)) false
        split
        · rename_i err hfor
          have hfor_eq := hfor.symm.trans (by
            first
              | exact hloop'
              | exact hcongr_eq.trans hloop'
              | (dsimp only [bind, Except.bind, pure, Except.pure] at hloop' ⊢; exact hloop')
              | (dsimp only [bind, Except.bind, pure, Except.pure] at hcongr_eq hloop' ⊢; exact hcongr_eq.trans hloop'))
          cases hfor_eq
        · rename_i v hfor
          have hfor_eq := hfor.symm.trans (by
            first
              | exact hloop'
              | exact hcongr_eq.trans hloop'
              | (dsimp only [bind, Except.bind, pure, Except.pure] at hloop' ⊢; exact hloop')
              | (dsimp only [bind, Except.bind, pure, Except.pure] at hcongr_eq hloop' ⊢; exact hcongr_eq.trans hloop'))
          injection hfor_eq with hv
          rw [hv]
          cases hall : (List.range' 0 (pat.size - 2)).all (fun k => (g k == 58) || isHexByte (g k))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [Except.ok.injEq, Bool.false_eq_true, false_iff]
            intro ⟨_, _, _, hchars, _⟩
            rw [List.all_eq_false] at hall
            obtain ⟨k, hk_mem, hk_bad⟩ := hall
            rw [List.mem_range'] at hk_mem
            have hk_lt : 1 + k < pat.size := by omega
            have hch := hchars (1 + k) (by omega) (by omega)
            have hgk : g k = pat[1 + k] := by simp [g, hk_lt]
            rw [hgk] at hk_bad
            rcases hch with hc | hh
            · simp [hc] at hk_bad
            · simp [hh] at hk_bad
          · simp only [↓reduceIte, Bool.false_or]
            simp only [Except.ok.injEq, List.any_eq_true]
            constructor
            · intro ⟨k, hk_mem, hk_colon⟩
              rw [List.mem_range'] at hk_mem
              have hk_lt : 1 + k < pat.size := by omega
              refine ⟨hge, hopen, trivial, ?_, ⟨1 + k, by omega, by omega, ?_⟩⟩
              · intro i hi1 hi2
                have hmem : i - 1 ∈ List.range' 0 (pat.size - 2) :=
                  List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩
                rw [List.all_eq_true] at hall
                have hok := hall (i - 1) hmem
                have hgi : g (i - 1) = pat[i] := by
                  simp only [g, show 1 + (i - 1) < pat.size by omega, ↓reduceDIte]
                  congr 1; omega
                rw [hgi] at hok
                simpa [Bool.or_eq_true, beq_iff_eq] using hok
              · have hgk : g k = pat[1 + k] := by simp [g, hk_lt]
                rw [hgk] at hk_colon
                exact beq_iff_eq.mp hk_colon
            · intro ⟨_, _, _, _, i, hi1, hi2, hci⟩
              refine ⟨i - 1, List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩, ?_⟩
              have hgi : g (i - 1) = pat[i] := by
                simp only [g, show 1 + (i - 1) < pat.size by omega, ↓reduceDIte]
                congr 1; omega
              rw [hgi, hci]; rfl
      · simp only [hget_last, beq_false_of_ne hclose, Bool.not_false, ↓reduceIte,
          Except.ok.injEq, Bool.false_eq_true, false_iff]
        intro ⟨_, _, hc, _, _⟩; exact hclose hc
    · simp only [show (pat[(0 : Int64).toInt.toNat]'(by omega) == 91) = false by
        simpa [h0_to] using beq_false_of_ne hopen, Bool.false_eq_true, Bool.not_false,
        ↓reduceIte, Except.ok.injEq, false_iff]
      intro ⟨_, ho, _, _, _⟩; exact hopen ho
  · constructor
    · intro h
      rw [policy_validate_ipv6_too_short pat (by omega)] at h
      cases h
    · intro ⟨h, _⟩; omega

theorem policy_validate_ipv6_no_colon (pat : Array UInt8) (hsz : pat.size < 2 ^ 63)
    (h : ∀ (i : Nat) (hi1 : 1 ≤ i) (hi2 : i < pat.size - 1), pat[i]'(by omega) ≠ 58) :
    policy_validate_ipv6_pattern pat ≠ .ok true := by
  intro heq
  obtain ⟨_, _, _, _, i, hi1, hi2, hci⟩ := (policy_validate_ipv6_spec pat hsz).mp heq
  exact h i hi1 hi2 hci

theorem policy_validate_ipv6_empty_brackets :
    policy_validate_ipv6_pattern #[91, 93] = .ok false := by
  decide

theorem policy_validate_ipv6_loopback :
    policy_validate_ipv6_pattern #[91, 58, 58, 49, 93] = .ok true := by
  apply (policy_validate_ipv6_spec #[91, 58, 58, 49, 93] (by simp)).mpr
  refine ⟨by simp, rfl, rfl, ?_, ⟨1, by omega, by simp, rfl⟩⟩
  intro i hi1 hi2
  simp at hi2
  match i, hi1, hi2 with
  | 1, _, _ => left; rfl
  | 2, _, _ => left; rfl
  | 3, _, _ => right; change isHexByte 49 = true; decide
  | n + 4, _, h => omega

-- Host-pattern domain loop characterization and leading/trailing/double dot & wildcard theorems.
private theorem domain_loop_spec (xs : List Nat) (prevDot : Bool)
    (f : Nat → Res UInt8) (g : Nat → UInt8)
    (hf : ∀ k ∈ xs, f k = .ok (g k)) :
    (match (ForIn.forIn xs ((none : Option Bool), prevDot)
      (fun k r => do
        let b ← f k
        if !(policy_is_valid_domain_byte b) then
          pure (ForInStep.done (some false, r.snd))
        else if b == 46 then
          if !(!r.snd) then
            pure (ForInStep.done (some false, r.snd))
          else
            pure (ForInStep.yield (r.fst, true))
        else
          pure (ForInStep.yield (r.fst, false)))) with
      | .ok (some r, _) => r
      | .ok (none, _) => true
      | .error _ => false) = true ↔
      (∀ k ∈ xs, policy_is_valid_domain_byte (g k) = true) ∧
      (∀ (j : Nat) (hj : j + 1 < xs.length),
        ¬ (g xs[j] = 46 ∧ g xs[j + 1] = 46)) ∧
      (∀ (hpos : 0 < xs.length), prevDot = true → g xs[0] ≠ 46) := by
  induction xs generalizing prevDot with
  | nil => simp [pure, Except.pure]
  | cons k rest ih =>
    rw [List.forIn_cons, hf k (by simp)]
    simp only [bind, Except.bind, pure, Except.pure]
    by_cases hval : policy_is_valid_domain_byte (g k) = true
    · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hdot : (g k == 46) = true
      · have hdot_eq : g k = 46 := beq_iff_eq.mp hdot
        simp only [hdot, ↓reduceIte]
        cases prevDot
        · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hrec := ih true (fun y hy => hf y (by simp [hy]))
          simp only [bind, Except.bind, pure, Except.pure] at hrec
          rw [hrec]
          constructor
          · intro ⟨hall, hdd, hfirst⟩
            refine ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl | hr; exact hval; exact hall y hr,
              ?_, fun _ h => by cases h⟩
            intro j hj
            cases j with
            | zero =>
              have hlen : 0 < rest.length := by simpa using hj
              intro ⟨_, h1⟩
              have h1' : g (rest[0]'hlen) = 46 := by simpa [List.getElem_cons_succ] using h1
              exact hfirst hlen trivial h1'
            | succ j' =>
              exact hdd j' (by simpa using hj)
          · intro ⟨hall, hdd, _⟩
            refine ⟨fun y hy => hall y (List.mem_cons_of_mem k hy),
              fun j hj => hdd (j + 1) (by simpa using hj),
              fun hlen _ h1 => hdd 0 (by simpa using hlen) ⟨hdot_eq, h1⟩⟩
        · simp [hdot_eq]
      · have hdot_ne : g k ≠ 46 := fun heq => hdot (beq_iff_eq.mpr heq)
        simp only [hdot, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih false (fun y hy => hf y (by simp [hy]))
        simp only [bind, Except.bind, pure, Except.pure] at hrec
        rw [hrec]
        constructor
        · intro ⟨hall, hdd, _⟩
          refine ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl | hr; exact hval; exact hall y hr,
            ?_, fun _ _ => hdot_ne⟩
          intro j hj
          cases j with
          | zero => intro ⟨h0, _⟩; exact hdot_ne h0
          | succ j' => exact hdd j' (by simpa using hj)
        · intro ⟨hall, hdd, _⟩
          refine ⟨fun y hy => hall y (List.mem_cons_of_mem k hy),
            fun j hj => hdd (j + 1) (by simpa using hj),
            fun _ h => by cases h⟩
    · simp only [hval, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro ⟨hall, _, _⟩
      exact hval (hall k (by simp))

private theorem policy_validate_host_domain_tail (pat : Array UInt8) (start : Nat)
    (hs_lt : start < pat.size) (hsz : pat.size ≤ 255) :
    (do
      let _h2 ← Hiss.get pat (Int64.ofNat start)
      let _h3 ← if _h2 != 46 then do
        let _h4 ← Hiss.get pat (Hiss.len pat - 1)
        pure (_h4 != 46)
      else pure false
      if !_h3 then return false
      let mut prev_dot := false
      for _h5 in [0 : Hiss.rangeCount (Int64.ofNat start) (Hiss.len pat)] do
        let i : Int64 := Int64.ofNat start + Int64.ofNat _h5
        let b := (← Hiss.get pat i)
        if !(policy_is_valid_domain_byte b) then return false
        if b == 46 then
          if !(!prev_dot) then return false
          prev_dot := true
        else
          prev_dot := false
      return true : Res Bool) = .ok true ↔
      pat[start]'(by omega) ≠ 46 ∧
      pat[pat.size - 1]'(by omega) ≠ 46 ∧
      (∀ (i : Nat) (hi1 : start ≤ i) (hi2 : i < pat.size),
        policy_is_valid_domain_byte (pat[i]'(by omega)) = true) ∧
      (∀ (i : Nat) (hi1 : start ≤ i) (hi2 : i + 1 < pat.size),
        ¬ (pat[i]'(by omega) = 46 ∧ pat[i + 1]'(by omega) = 46)) := by
  have hlen : (Hiss.len pat).toInt = (pat.size : Int) := int64_toInt_ofNat_lt (by omega)
  have hst_to : (Int64.ofNat start).toInt = (start : Int) := int64_toInt_ofNat_lt (by omega)
  have hlast_to : (Hiss.len pat - 1).toInt = (pat.size : Int) - 1 := by
    rw [int64_sub_one_toInt (Hiss.len pat) (by omega), hlen]
  rw [Hiss.get_of_bounds pat (Int64.ofNat start) (by omega) (by omega)]
  simp only [show (Int64.ofNat start).toInt.toNat = start by omega, bind, Except.bind, pure, Except.pure]
  by_cases hlead : pat[start]'(by omega) = 46
  · simp [hlead]
  · simp only [show (pat[start]'(by omega) != 46) = true by exact bne_iff_ne.mpr hlead, ↓reduceIte]
    rw [Hiss.get_of_bounds pat (Hiss.len pat - 1) (by omega) (by omega)]
    have hlast_idx : (Hiss.len pat - 1).toInt.toNat = pat.size - 1 := by omega
    have hget_last : pat[(Hiss.len pat - 1).toInt.toNat]'(by omega) = pat[pat.size - 1]'(by omega) := by
      congr 1
    by_cases htrail : pat[pat.size - 1]'(by omega) = 46
    · simp only [hget_last, htrail, bne_self_eq_false, Bool.not_false, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, Except.ok.injEq, Bool.false_eq_true, false_iff]
      intro ⟨_, ht, _, _⟩
      exact ht rfl
    · simp only [hget_last, bne_iff_ne.mpr htrail, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hrc : Hiss.rangeCount (Int64.ofNat start) (Hiss.len pat) = pat.size - start := by
        unfold Hiss.rangeCount; rw [hst_to, hlen]; split <;> omega
      rw [hrc, Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.start, Std.Legacy.Range.size, Std.Legacy.Range.step,
        Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
      let f : Nat → Res UInt8 := fun k => Hiss.get pat (Int64.ofNat start + Int64.ofNat k)
      let g : Nat → UInt8 := fun k => if hk : start + k < pat.size then pat[start + k] else 0
      have hf : ∀ k ∈ List.range' 0 (pat.size - start), f k = .ok (g k) := by
        intro k hk
        rw [List.mem_range'] at hk
        have hk_lt : start + k < pat.size := by omega
        have hk_to : (Int64.ofNat start + Int64.ofNat k).toInt = (start : Int) + k := by
          have := int64_add_ofNat_toInt (Int64.ofNat start) k (by omega) (by rw [hst_to]; omega)
          rwa [hst_to] at this
        dsimp only [f, g]
        rw [Hiss.get_of_bounds pat (Int64.ofNat start + Int64.ofNat k) (by omega) (by omega)]
        have hidx : (Int64.ofNat start + Int64.ofNat k).toInt.toNat = start + k := by omega
        simp only [hk_lt, ↓reduceDIte]
        exact congrArg Except.ok (by congr 1)
      have hd := domain_loop_spec (List.range' 0 (pat.size - start)) false f g hf
      have hres_iff : ∀ (x : Res (Option Bool × Bool)),
          ((match x with
            | Except.ok (some r, _) => pure r
            | Except.ok (none, _) => pure true
            | Except.error e => Except.error e) = Except.ok true) ↔
          ((match x with
            | Except.ok (some r, _) => r
            | Except.ok (none, _) => true
            | Except.error _ => false) = true) := by
        intro x
        cases x with
        | error e => simp
        | ok p => rcases p with ⟨opt, b⟩; cases opt <;> simp [pure, Except.pure]
      have hres_eq := hres_iff (ForIn.forIn (List.range' 0 (pat.size - start))
        ((none : Option Bool), false)
        (fun k r => do
          let b ← f k
          if !(policy_is_valid_domain_byte b) then
            pure (ForInStep.done (some false, r.snd))
          else if b == 46 then
            if !(!r.snd) then
              pure (ForInStep.done (some false, r.snd))
            else
              pure (ForInStep.yield (r.fst, true))
          else
            pure (ForInStep.yield (r.fst, false))))
      have hbody_dom :
          (fun (k : Nat) (r : Option Bool × Bool) =>
            (do
              let i : Int64 := Int64.ofNat start + Int64.ofNat k
              let b ← Hiss.get pat i
              if !(policy_is_valid_domain_byte b) then
                pure (ForInStep.done (some false, r.snd))
              else if b == 46 then
                if !(!r.snd) then
                  pure (ForInStep.done (some false, r.snd))
                else
                  pure (ForInStep.yield (r.fst, true))
              else
                pure (ForInStep.yield (r.fst, false)) : Res (ForInStep (Option Bool × Bool)))) =
          (fun k r => do
            let b ← f k
            if !(policy_is_valid_domain_byte b) then
              pure (ForInStep.done (some false, r.snd))
            else if b == 46 then
              if !(!r.snd) then
                pure (ForInStep.done (some false, r.snd))
              else
                pure (ForInStep.yield (r.fst, true))
            else
              pure (ForInStep.yield (r.fst, false))) := rfl
      have hdom_eq :
          ForIn.forIn (List.range' 0 (pat.size - start)) ((none : Option Bool), false)
            (fun (k : Nat) (r : Option Bool × Bool) =>
              (do
                let i : Int64 := Int64.ofNat start + Int64.ofNat k
                let b ← Hiss.get pat i
                if !(policy_is_valid_domain_byte b) then
                  pure (ForInStep.done (some false, r.snd))
                else if b == 46 then
                  if !(!r.snd) then
                    pure (ForInStep.done (some false, r.snd))
                  else
                    pure (ForInStep.yield (r.fst, true))
                else
                  pure (ForInStep.yield (r.fst, false)) : Res (ForInStep (Option Bool × Bool)))) =
          ForIn.forIn (List.range' 0 (pat.size - start)) ((none : Option Bool), false)
            (fun k r => do
              let b ← f k
              if !(policy_is_valid_domain_byte b) then
                pure (ForInStep.done (some false, r.snd))
              else if b == 46 then
                if !(!r.snd) then
                  pure (ForInStep.done (some false, r.snd))
                else
                  pure (ForInStep.yield (r.fst, true))
              else
                pure (ForInStep.yield (r.fst, false))) := by
        rw [hbody_dom]
      have hcongr_dom : ∀ (xs : List Nat) (pd : Bool),
          ForIn.forIn xs ((none : Option Bool), pd)
            (fun (k : Nat) (r : Option Bool × Bool) =>
              (do
                let i : Int64 := Int64.ofNat start + Int64.ofNat k
                let b ← Hiss.get pat i
                if !(policy_is_valid_domain_byte b) then
                  pure (ForInStep.done (some false, r.snd))
                else if b == 46 then
                  if !(!r.snd) then
                    pure (ForInStep.done (some false, r.snd))
                  else
                    pure (ForInStep.yield (none, true))
                else
                  pure (ForInStep.yield (none, false)) : Res (ForInStep (Option Bool × Bool)))) =
          ForIn.forIn xs ((none : Option Bool), pd)
            (fun k r => do
              let b ← f k
              if !(policy_is_valid_domain_byte b) then
                pure (ForInStep.done (some false, r.snd))
              else if b == 46 then
                if !(!r.snd) then
                  pure (ForInStep.done (some false, r.snd))
                else
                  pure (ForInStep.yield (r.fst, true))
              else
                pure (ForInStep.yield (r.fst, false))) := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons k rest ih_c =>
          intro pd
          rw [List.forIn_cons, List.forIn_cons]
          dsimp only [f]
          cases Hiss.get pat (Int64.ofNat start + Int64.ofNat k) with
          | error e => simp [bind, Except.bind, pure, Except.pure]
          | ok b =>
            simp only [bind, Except.bind, pure, Except.pure]
            by_cases hv : policy_is_valid_domain_byte b = true
            · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hc : (b == 46) = true
              · simp only [hc, ↓reduceIte]
                cases pd
                · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact ih_c true
                · simp
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                exact ih_c false
            · simp [Bool.eq_false_iff.mpr hv]
      have hbody_rhs :
          ((match (ForIn.forIn (List.range' 0 (pat.size - start)) ((none : Option Bool), false)
            (fun k r => do
              let b ← f k
              if !(policy_is_valid_domain_byte b) then
                pure (ForInStep.done (some false, r.snd))
              else if b == 46 then
                if !(!r.snd) then
                  pure (ForInStep.done (some false, r.snd))
                else
                  pure (ForInStep.yield (r.fst, true))
              else
                pure (ForInStep.yield (r.fst, false)))) with
            | Except.ok (some r, _) => pure r
            | Except.ok (none, _) => pure true
            | Except.error e => Except.error e) = Except.ok true) ↔
          (pat[start]'(by omega) ≠ 46 ∧
           pat[pat.size - 1]'(by omega) ≠ 46 ∧
           (∀ (i : Nat) (hi1 : start ≤ i) (hi2 : i < pat.size),
             policy_is_valid_domain_byte (pat[i]'(by omega)) = true) ∧
           (∀ (i : Nat) (hi1 : start ≤ i) (hi2 : i + 1 < pat.size),
             ¬ (pat[i]'(by omega) = 46 ∧ pat[i + 1]'(by omega) = 46))) := by
        rw [hres_eq, hd]
        constructor
        · intro ⟨hall, hdd, _⟩
          refine ⟨hlead, htrail, ?_, ?_⟩
          · intro i hi1 hi2
            have hmem : i - start ∈ List.range' 0 (pat.size - start) :=
              List.mem_range'.mpr ⟨i - start, by omega, by omega⟩
            have hok := hall (i - start) hmem
            have hgi : g (i - start) = pat[i] := by
              simp only [g, show start + (i - start) < pat.size by omega, ↓reduceDIte]
              congr 1; omega
            rwa [hgi] at hok
          · intro i hi1 hi2
            have hj : (i - start) + 1 < (List.range' 0 (pat.size - start)).length := by
              simp; omega
            have hne := hdd (i - start) hj
            have hx0 : (List.range' 0 (pat.size - start))[i - start]'(by simp; omega) = i - start := by
              simp [List.getElem_range']
            have hx1 : (List.range' 0 (pat.size - start))[(i - start) + 1]'hj = (i - start) + 1 := by
              simp [List.getElem_range']
            rw [hx0, hx1] at hne
            have hgi0 : g (i - start) = pat[i] := by
              simp only [g, show start + (i - start) < pat.size by omega, ↓reduceDIte]
              congr 1; omega
            have hgi1 : g ((i - start) + 1) = pat[i + 1] := by
              simp only [g, show start + ((i - start) + 1) < pat.size by omega, ↓reduceDIte]
              congr 1; omega
            rwa [hgi0, hgi1] at hne
        · intro ⟨_, _, hall, hdd⟩
          refine ⟨?_, ?_, fun _ h => by cases h⟩
          · intro k hk
            rw [List.mem_range'] at hk
            have hgk : g k = pat[start + k]'(by omega) := by simp [g, show start + k < pat.size by omega]
            rw [hgk]; exact hall (start + k) (by omega) (by omega)
          · intro j hj
            have hj_lt : j + 1 < pat.size - start := by simpa using hj
            have hx0 : (List.range' 0 (pat.size - start))[j]'(by simp; omega) = j := by
              simp [List.getElem_range']
            have hx1 : (List.range' 0 (pat.size - start))[j + 1]'hj = j + 1 := by
              simp [List.getElem_range']
            rw [hx0, hx1]
            have hgk0 : g j = pat[start + j]'(by omega) := by simp [g, show start + j < pat.size by omega]
            have hgk1 : g (j + 1) = pat[start + (j + 1)]'(by omega) := by
              simp [g, show start + (j + 1) < pat.size by omega]
            rw [hgk0, hgk1]
            have h := hdd (start + j) (by omega) (by omega)
            simpa [Nat.add_assoc] using h
      split
      · rename_i err hfor
        have hfor_eq := hfor.symm.trans (by
          first
            | exact hdom_eq
            | exact hcongr_dom (List.range' 0 (pat.size - start)) false
            | (dsimp only [bind, Except.bind, pure, Except.pure] at hdom_eq ⊢; exact hdom_eq)
            | (dsimp only [bind, Except.bind, pure, Except.pure] at hcongr_dom ⊢; exact hcongr_dom (List.range' 0 (pat.size - start)) false))
        refine Iff.trans ?_ hbody_rhs
        rw [← hfor_eq]
      · rename_i v hfor
        have hfor_eq := hfor.symm.trans (by
          first
            | exact hdom_eq
            | exact hcongr_dom (List.range' 0 (pat.size - start)) false
            | (dsimp only [bind, Except.bind, pure, Except.pure] at hdom_eq ⊢; exact hdom_eq)
            | (dsimp only [bind, Except.bind, pure, Except.pure] at hcongr_dom ⊢; exact hcongr_dom (List.range' 0 (pat.size - start)) false))
        refine Iff.trans ?_ hbody_rhs
        rw [← hfor_eq]
        rcases v with ⟨opt, b⟩; cases opt <;> exact Iff.rfl

theorem policy_validate_host_ipv6_dispatch (pat : Array UInt8)
    (h1 : 0 < pat.size) (h2 : pat.size ≤ 255) (hb : pat[0]'(by omega) = 91) :
    policy_validate_host_pattern pat = policy_validate_ipv6_pattern pat := by
  have hlen : (Hiss.len pat).toInt = (pat.size : Int) := int64_toInt_ofNat_lt (by omega)
  have h0_to : (0 : Int64).toInt = 0 := by decide
  have hguard : (decide (Hiss.len pat > 0) && decide (Hiss.len pat ≤ 255)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact Int64.lt_iff_toInt_lt.mpr (by rw [h0_to]; omega)
    · exact Int64.le_iff_toInt_le.mpr (by rw [show (255 : Int64).toInt = 255 by decide]; omega)
  unfold policy_validate_host_pattern
  simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds pat 0 (by decide) (by rw [h0_to]; omega)]
  simp [hb, bind, Except.bind, pure, Except.pure]

theorem policy_validate_host_wildcard_too_short (pat : Array UInt8)
    (h1 : 0 < pat.size) (h2 : pat.size < 3) (hb : pat[0]'(by omega) = 42) :
    policy_validate_host_pattern pat = .ok false := by
  have hlen : (Hiss.len pat).toInt = (pat.size : Int) := int64_toInt_ofNat_lt (by omega)
  have h0_to : (0 : Int64).toInt = 0 := by decide
  have hguard : (decide (Hiss.len pat > 0) && decide (Hiss.len pat ≤ 255)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact Int64.lt_iff_toInt_lt.mpr (by rw [h0_to]; omega)
    · exact Int64.le_iff_toInt_le.mpr (by rw [show (255 : Int64).toInt = 255 by decide]; omega)
  have hshort : ¬ (Hiss.len pat >= 3) := by
    intro hh; have := Int64.le_iff_toInt_le.mp hh
    have h3 : (3 : Int64).toInt = 3 := by decide
    omega
  unfold policy_validate_host_pattern
  simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds pat 0 (by decide) (by rw [h0_to]; omega)]
  simp [hb, hshort, pure, Except.pure]

theorem policy_validate_host_wildcard_ipv6 (pat : Array UInt8)
    (h1 : 3 ≤ pat.size) (h2 : pat.size ≤ 255)
    (hw0 : pat[0]'(by omega) = 42) (hw1 : pat[1]'(by omega) = 46)
    (hw2 : pat[2]'(by omega) = 91) :
    policy_validate_host_pattern pat = .ok false := by
  have hlen : (Hiss.len pat).toInt = (pat.size : Int) := int64_toInt_ofNat_lt (by omega)
  have h0_to : (0 : Int64).toInt = 0 := by decide
  have h1_to : (1 : Int64).toInt = 1 := by decide
  have h2_to : (2 : Int64).toInt = 2 := by decide
  have hguard : (decide (Hiss.len pat > 0) && decide (Hiss.len pat ≤ 255)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact Int64.lt_iff_toInt_lt.mpr (by rw [h0_to]; omega)
    · exact Int64.le_iff_toInt_le.mpr (by rw [show (255 : Int64).toInt = 255 by decide]; omega)
  have hge3 : Hiss.len pat >= 3 := by
    change (3 : Int64) ≤ Hiss.len pat
    exact Int64.le_iff_toInt_le.mpr (by rw [show (3 : Int64).toInt = 3 by decide]; omega)
  unfold policy_validate_host_pattern
  simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds pat 0 (by decide) (by rw [h0_to]; omega)]
  simp only [show (0 : Int64).toInt.toNat = 0 by decide, hw0, beq_self_eq_true, ↓reduceIte,
    hge3, bind, Except.bind, pure, Except.pure]
  rw [Hiss.get_of_bounds pat 1 (by decide) (by rw [h1_to]; omega)]
  simp only [show (1 : Int64).toInt.toNat = 1 by decide, hw1, beq_self_eq_true, ↓reduceIte,
    Bool.not_true, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
  rw [Hiss.get_of_bounds pat 2 (by decide) (by rw [h2_to]; omega)]
  simp [show (2 : Int64).toInt.toNat = 2 by decide, hw2]

theorem policy_validate_host_wildcard_soundness (pat : Array UInt8)
    (h0 : 0 < pat.size) (hw : pat[0]'(by omega) = 42)
    (hsz : pat.size < 2 ^ 63)
    (hok : policy_validate_host_pattern pat = .ok true) :
    ∃ (h3 : 3 ≤ pat.size) (_h255 : pat.size ≤ 255),
      pat[1]'(by omega) = 46 ∧
      pat[2]'(by omega) ≠ 91 ∧
      pat[2]'(by omega) ≠ 46 ∧
      pat[pat.size - 1]'(by omega) ≠ 46 ∧
      (∀ (i : Nat) (hi1 : 2 ≤ i) (hi2 : i < pat.size),
        policy_is_valid_domain_byte (pat[i]'(by omega)) = true) ∧
      (∀ (i : Nat) (hi1 : 2 ≤ i) (hi2 : i + 1 < pat.size),
        ¬ (pat[i]'(by omega) = 46 ∧ pat[i + 1]'(by omega) = 46)) := by
  by_cases h255 : pat.size ≤ 255
  · by_cases h3 : 3 ≤ pat.size
    · have hlen : (Hiss.len pat).toInt = (pat.size : Int) := int64_toInt_ofNat_lt (by omega)
      have h0_to : (0 : Int64).toInt = 0 := by decide
      have h1_to : (1 : Int64).toInt = 1 := by decide
      have h2_to : (2 : Int64).toInt = 2 := by decide
      have hguard : (decide (Hiss.len pat > 0) && decide (Hiss.len pat ≤ 255)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact Int64.lt_iff_toInt_lt.mpr (by rw [h0_to]; omega)
        · exact Int64.le_iff_toInt_le.mpr (by rw [show (255 : Int64).toInt = 255 by decide]; omega)
      have hge3 : Hiss.len pat >= 3 := by
        change (3 : Int64) ≤ Hiss.len pat
        exact Int64.le_iff_toInt_le.mpr (by rw [show (3 : Int64).toInt = 3 by decide]; omega)
      unfold policy_validate_host_pattern at hok
      simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      rw [Hiss.get_of_bounds pat 0 (by decide) (by rw [h0_to]; omega)] at hok
      simp only [show (0 : Int64).toInt.toNat = 0 by decide, hw, beq_self_eq_true, ↓reduceIte,
        hge3, bind, Except.bind, pure, Except.pure] at hok
      rw [Hiss.get_of_bounds pat 1 (by decide) (by rw [h1_to]; omega)] at hok
      by_cases hw1 : pat[1]'(by omega) = 46
      · simp only [show (1 : Int64).toInt.toNat = 1 by decide, hw1, beq_self_eq_true, ↓reduceIte,
          Bool.not_true, Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at hok
        rw [Hiss.get_of_bounds pat 2 (by decide) (by rw [h2_to]; omega)] at hok
        by_cases hw2 : pat[2]'(by omega) = 91
        · simp [show (2 : Int64).toInt.toNat = 2 by decide, hw2] at hok
        · simp only [show (pat[(2 : Int64).toInt.toNat]'(by omega) == 91) = false by
            simpa [show (2 : Int64).toInt.toNat = 2 by decide] using beq_false_of_ne hw2,
            Bool.false_eq_true, ↓reduceIte] at hok
          have htail := policy_validate_host_domain_tail pat 2 (by omega) h255
          rw [Hiss.get_of_bounds pat (Int64.ofNat 2) (by decide) (by rw [int64_toInt_ofNat_lt (by omega)]; omega)] at htail
          have ⟨hlead, htrail, hall, hdd⟩ := htail.mp hok
          exact ⟨h3, h255, hw1, hw2, hlead, htrail, hall, hdd⟩
      · simp [show (pat[(1 : Int64).toInt.toNat]'(by omega) == 46) = false by
          simpa [show (1 : Int64).toInt.toNat = 1 by decide] using beq_false_of_ne hw1,
          Bool.not_false, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hok
        simp_all
    · rw [policy_validate_host_wildcard_too_short pat h0 (by omega) hw] at hok
      cases hok
  · rw [policy_validate_host_too_long pat (by omega) hsz] at hok
    cases hok

theorem policy_validate_host_domain_iff (pat : Array UInt8)
    (h1 : 0 < pat.size) (h2 : pat.size ≤ 255)
    (hno_wild : pat[0]'(by omega) ≠ 42) (hno_ipv6 : pat[0]'(by omega) ≠ 91) :
    policy_validate_host_pattern pat = .ok true ↔
      pat[0]'(by omega) ≠ 46 ∧
      pat[pat.size - 1]'(by omega) ≠ 46 ∧
      (∀ (i : Nat) (hi : i < pat.size),
        policy_is_valid_domain_byte (pat[i]'(by omega)) = true) ∧
      (∀ (i : Nat) (hi : i + 1 < pat.size),
        ¬ (pat[i]'(by omega) = 46 ∧ pat[i + 1]'(by omega) = 46)) := by
  have hlen : (Hiss.len pat).toInt = (pat.size : Int) := int64_toInt_ofNat_lt (by omega)
  have h0_to : (0 : Int64).toInt = 0 := by decide
  have hguard : (decide (Hiss.len pat > 0) && decide (Hiss.len pat ≤ 255)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact Int64.lt_iff_toInt_lt.mpr (by rw [h0_to]; omega)
    · exact Int64.le_iff_toInt_le.mpr (by rw [show (255 : Int64).toInt = 255 by decide]; omega)
  unfold policy_validate_host_pattern
  simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds pat 0 (by decide) (by rw [h0_to]; omega)]
  simp only [show (pat[(0 : Int64).toInt.toNat]'(by rw [h0_to]; omega) == 42) = false by
    simpa [show (0 : Int64).toInt.toNat = 0 by decide] using beq_false_of_ne hno_wild,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  simp only [show (pat[(0 : Int64).toInt.toNat]'(by rw [h0_to]; omega) == 91) = false by
    simpa [show (0 : Int64).toInt.toNat = 0 by decide] using beq_false_of_ne hno_ipv6,
    Bool.false_eq_true, ↓reduceIte]
  have htail := policy_validate_host_domain_tail pat 0 h1 h2
  have h0eq : Int64.ofNat 0 = (0 : Int64) := rfl
  rw [Hiss.get_of_bounds pat (Int64.ofNat 0) (by decide) (by rw [int64_toInt_ofNat_lt (by omega)]; omega)] at htail
  dsimp only [bind, Except.bind, pure, Except.pure] at htail
  simp only [h0eq] at htail
  rw [htail]
  constructor
  · intro ⟨hlead, htrail, hall, hdd⟩
    exact ⟨hlead, htrail, fun i hi => hall i (Nat.zero_le i) hi,
      fun i hi => hdd i (Nat.zero_le i) hi⟩
  · intro ⟨hlead, htrail, hall, hdd⟩
    exact ⟨hlead, htrail, fun i _ hi => hall i hi,
      fun i _ hi => hdd i hi⟩

theorem policy_validate_host_leading_dot (pat : Array UInt8)
    (h1 : 0 < pat.size) (h2 : pat.size ≤ 255) (hb : pat[0]'(by omega) = 46) :
    policy_validate_host_pattern pat ≠ .ok true := by
  intro hok
  have ⟨hl, _⟩ := (policy_validate_host_domain_iff pat h1 h2 (by rw [hb]; decide) (by rw [hb]; decide)).mp hok
  exact hl hb

theorem policy_validate_host_trailing_dot (pat : Array UInt8)
    (h1 : 0 < pat.size) (h2 : pat.size ≤ 255)
    (hno_wild : pat[0]'(by omega) ≠ 42) (hno_ipv6 : pat[0]'(by omega) ≠ 91)
    (hb : pat[pat.size - 1]'(by omega) = 46) :
    policy_validate_host_pattern pat ≠ .ok true := by
  intro hok
  have ⟨_, ht, _, _⟩ := (policy_validate_host_domain_iff pat h1 h2 hno_wild hno_ipv6).mp hok
  exact ht hb

theorem policy_validate_host_double_dot (pat : Array UInt8)
    (h1 : 0 < pat.size) (h2 : pat.size ≤ 255)
    (hno_wild : pat[0]'(by omega) ≠ 42) (hno_ipv6 : pat[0]'(by omega) ≠ 91)
    (i : Nat) (hi : i + 1 < pat.size)
    (hd0 : pat[i]'(by omega) = 46) (hd1 : pat[i + 1]'(by omega) = 46) :
    policy_validate_host_pattern pat ≠ .ok true := by
  intro hok
  have ⟨_, _, _, hdd⟩ := (policy_validate_host_domain_iff pat h1 h2 hno_wild hno_ipv6).mp hok
  exact hdd i hi ⟨hd0, hd1⟩

theorem policy_validate_host_wildcard_leading_dot (pat : Array UInt8)
    (h1 : 3 ≤ pat.size) (h2 : pat.size ≤ 255)
    (hw0 : pat[0]'(by omega) = 42) (hw1 : pat[1]'(by omega) = 46)
    (hw2 : pat[2]'(by omega) = 46) :
    policy_validate_host_pattern pat ≠ .ok true := by
  intro hok
  obtain ⟨_, _, _, _, hne46, _, _, _⟩ :=
    policy_validate_host_wildcard_soundness pat (by omega) hw0 (by omega) hok
  exact hne46 hw2

theorem policy_validate_host_wildcard_trailing_dot (pat : Array UInt8)
    (h1 : 3 ≤ pat.size) (h2 : pat.size ≤ 255)
    (hw0 : pat[0]'(by omega) = 42) (hw1 : pat[1]'(by omega) = 46)
    (hlast : pat[pat.size - 1]'(by omega) = 46) :
    policy_validate_host_pattern pat ≠ .ok true := by
  intro hok
  obtain ⟨_, _, _, _, _, hntrail, _, _⟩ :=
    policy_validate_host_wildcard_soundness pat (by omega) hw0 (by omega) hok
  exact hntrail hlast

end HissAnserProofs.PolicyProps
