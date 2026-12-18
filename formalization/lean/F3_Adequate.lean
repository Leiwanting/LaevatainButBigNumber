/- F3_Adequate.lean -- Stage F3 (A-grade argument as a precise interface)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 / 7(a) and section 3; serves
   STATUS.md #6 ("Rayo's Number < L"), #7, #8 (grade A).

   WHAT THIS FILE DOES: it collapses the two remaining gaps into ONE explicit
   mathematical hypothesis, AdequateStep M f K:
     .interp  = G1' closed (an Interpretation for the REAL oracle step
                satStr M f -> satStr M (RRf M f))
     .gain n  = G2 closed (DiagonalGainVia, the Rayo diagonalisation
                existence lemma) at every budget n
   Then it proves the whole 9-step chain conditionally, giving a
   machine-checked CONDITIONAL form of STATUS.md #6:
       R_1(N) < R_10(N + 9K).
   Adding RR_budget_mono and budget_shift_necessary shows exactly why the
   "9K" budget shift is a real cost, not a cosmetic one.

   THIS IS NOT A PROOF OF #6. AdequateStep is an unconstructed parameter
   (a structure field, NOT an axiom). F2_Sat.Model keeps the ambient theory
   opaque, so neither .interp nor .gain is discharged here. The gain is that
   "structural reason" (grade A) is replaced by one precise existence
   statement that a future formalisation must satisfy.
   STATUS.md's 15 assertion grades are unchanged. NO axioms, NO large
   cardinals. -/

import F1_EnumExact
import F2_RR
import F3_Hierarchy
import F3_Monotonicity
import F3_Interpretation

namespace F3Adequate

open F2Nam

-- The single explicit hypothesis capturing both gaps.
structure AdequateStep (M : F2Sat.Model) (f : Nat → Nat) (K : Nat) where
  interp : F3Interpretation.Interpretation
             (F2Sat.satStr M f)
             (F2Sat.satStr M (F3Hierarchy.RRf M f)) K
  gain : ∀ n, F3Interpretation.DiagonalGainVia
             (F2Sat.satStr M f)
             (F2Sat.satStr M (F3Hierarchy.RRf M f)) n K

theorem interp_of_adequate (M : F2Sat.Model) (f : Nat → Nat) (K : Nat)
    (A : AdequateStep M f K) : F3Interpretation.G1Closed M f K :=
  ⟨A.interp⟩

-- One R_k -> R_{k+1} step, strict, with the budget shift K.
theorem step_strict_of_adequate (M : F2Sat.Model) (f : Nat → Nat)
    (K n : Nat) (A : AdequateStep M f K) :
    RR (F2Sat.satStr M f) n <
    RR (F2Sat.satStr M (F3Hierarchy.RRf M f)) (n + K) :=
  F3Interpretation.RR_strict_via _ _ K n A.interp (A.gain n)

-- RR is monotone in the budget itself (pure combinatorics, fully proved).
theorem namList_budget_mono (sat : Formula → Nat → Prop) (n n' : Nat)
    (h : n ≤ n') : ∀ m, m ∈ namList sat n → m ∈ namList sat n' := by
  intro m hm
  have hm' := (namList_exact sat n m).1 hm
  rcases hm' with ⟨phi, hlen, hu⟩
  exact (namList_exact sat n' m).2 ⟨phi, Nat.le_trans hlen h, hu⟩

theorem RR_budget_mono (sat : Formula → Nat → Prop) (n n' : Nat)
    (h : n ≤ n') : RR sat n ≤ RR sat n' := by
  have hle := F3Monotonicity.listMax_mono_of_subset
                (namList sat n) (namList sat n')
                (namList_budget_mono sat n n' h)
  unfold RR
  omega

-- The k+1-step chain, from an AdequateStep at each of the first k+1 layers.
theorem chain_strict (M : F2Sat.Model) (K : Nat) : ∀ (k : Nat),
    (∀ j, j < k + 1 → AdequateStep M (F3Hierarchy.Rk M j) K) →
    ∀ n, RR (F2Sat.satStr M (F3Hierarchy.Rk M 0)) n <
         RR (F2Sat.satStr M (F3Hierarchy.Rk M (k + 1))) (n + (k + 1) * K) := by
  intro k
  induction k with
  | zero =>
      intro A n
      have hst := step_strict_of_adequate M (F3Hierarchy.Rk M 0) K n (A 0 (by omega))
      have heq : F3Hierarchy.RRf M (F3Hierarchy.Rk M 0) =
                 F3Hierarchy.Rk M 1 := by
        simp [F3Hierarchy.Rk, F3Hierarchy.RRf]
      rw [heq] at hst
      simpa using hst
  | succ k ih =>
      intro A n
      have hih := ih (fun j hj => A j (by omega)) n
      have hst := step_strict_of_adequate M (F3Hierarchy.Rk M (k + 1)) K
                    (n + (k + 1) * K) (A (k + 1) (by omega))
      have heq : F3Hierarchy.RRf M (F3Hierarchy.Rk M (k + 1)) =
                 F3Hierarchy.Rk M (k + 2) := by
        simp [F3Hierarchy.Rk, F3Hierarchy.RRf]
      rw [heq] at hst
      have hb : n + (k + 1) * K + K = n + (k + 2) * K := by
        simp [Nat.add_mul, Nat.succ_mul, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [hb] at hst
      have hres := Nat.lt_trans hih hst
      simpa [Nat.add_assoc] using hres

-- CONDITIONAL STATUS.md #6. Note the right-hand budget is N + 9K, not N:
-- L = R_10(N) is evaluated at the ORIGINAL budget, so the literal claim
-- still needs K = 0 (or a gain with no budget shift).
theorem rayo_lt_L_of_adequate (M : F2Sat.Model) (K : Nat)
    (A : ∀ j, j < 9 → AdequateStep M (F3Hierarchy.Rk M j) K) :
    F3Hierarchy.Rk M 1 (10 ^ 100) <
    F3Hierarchy.Rk M 10 (10 ^ 100 + 9 * K) := by
  have h := chain_strict M K 8 A (10 ^ 100)
  simpa [F3Hierarchy.Rk, F3Hierarchy.RRf, F2RR.rr] using h

-- When K = 0 the shift vanishes and we get the LITERAL #6 form.
-- (K = 0 means the identity-budget interpretation; g1_not_automatic's
-- mechanism warns this is the hard case, not a free one.)
theorem rayo_lt_L_literal_of_adequate0 (M : F2Sat.Model)
    (A : ∀ j, j < 9 → AdequateStep M (F3Hierarchy.Rk M j) 0) :
    F3Hierarchy.Rk M 1 (10 ^ 100) < F3Hierarchy.Rk M 10 (10 ^ 100) := by
  simpa using rayo_lt_L_of_adequate M 0 A

-- Why the shift cannot be dropped in general: a checked toy where
-- RR sat n < RR sat' (n+K) holds but RR sat n < RR sat' n fails.
theorem namList_toyB_0_empty : ∀ m, m ∉ namList F3Interpretation.toyB 0 := by
  intro m hm
  have h := (namList_exact F3Interpretation.toyB 0 m).1 hm
  rcases h with ⟨phi, hlen, hu⟩
  have hphi : phi = [] := by
    cases phi with
    | nil => rfl
    | cons s t =>
        simp [size] at hlen
        have hp := F1Enum.symSize_pos s
        omega
  subst phi
  dsimp [UniqueNames, F3Interpretation.toyB] at hu
  simpa using hu.1

theorem RR_toyB_0_le_one : RR F3Interpretation.toyB 0 ≤ 1 := by
  have h0 : listMax (namList F3Interpretation.toyB 0) = 0 :=
    F3Monotonicity.listMax_eq_zero_of_no_mem _ namList_toyB_0_empty
  unfold RR
  omega

theorem three_in_toyA_0 : 3 ∈ namList F3Interpretation.toyA 0 := by
  apply (namList_exact F3Interpretation.toyA 0 3).2
  refine ⟨[], by simp [size], ?_⟩
  dsimp [UniqueNames, F3Interpretation.toyA]
  constructor
  · simp
  · intro m' hm'
    omega

theorem RR_toyA_0_ge_four : 4 ≤ RR F3Interpretation.toyA 0 := by
  have h := le_listMax (namList F3Interpretation.toyA 0) 3 three_in_toyA_0
  unfold RR
  omega

theorem budget_shift_necessary :
    ∃ (sat sat' : Formula → Nat → Prop) (n K : Nat),
      RR sat n < RR sat' (n + K) ∧ ¬ RR sat n < RR sat' n := by
  refine ⟨F3Interpretation.toyA, F3Interpretation.toyB, 0, 1, ?_, ?_⟩
  · simpa using F3Interpretation.toy_RR_strict_via 0
  · have h1 := RR_toyA_0_ge_four
    have h2 := RR_toyB_0_le_one
    omega

end F3Adequate
