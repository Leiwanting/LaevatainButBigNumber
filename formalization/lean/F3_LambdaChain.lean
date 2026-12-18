/- F3_LambdaChain.lean -- Stage F3 (the Lambda_1 < Lambda_2 < Lambda_3 chain:
   a fully constructive strict chain, and why the REAL chain is not free)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 ("strictly increasing chain
   Lambda_1 < Lambda_2 < Lambda_3", "each layer does one Rayo-style
   diagonalisation within the same 10^100 symbol budget") and section 7(a);
   serves STATUS.md #6, #7, #8, #9 (grades A / U).

   WHAT THIS FILE ACTUALLY PROVES (no parameters, no axioms, no holes):
   Take three concrete semantics on the SAME Lambda_3 alphabet, each a
   strict extension of the previous one's named fragment:
     satA names only 3;  satB adds 7 via the Sigma_2 symbol const 0;
     satC adds 11 via the Henkin symbol theta 0.
   Then, for EVERY budget n >= 1:
     - namList3 satA n  <=  namList3 satB n  <=  namList3 satC n
       (name-set inclusion, from preserves, with NO budget shift);
     - RR3 satA n = 4,  RR3 satB n = 8,  RR3 satC n = 12;
     - hence RR3 satA n < RR3 satB n < RR3 satC n  (the strict chain).
   All of this is machine-checked, fully constructive, and uses no
   Sem3.embeds field, no F2Sat.Model, no set theory.

   WHAT THIS FILE DOES NOT PROVE (read before celebrating):
   This is the CHAIN SHAPE / MECHANISM, not DEFINITION.md section 4's real
   numerical chain. satA / satB / satC are toy semantics whose denotations
   are fixed by hand; the real c_i / F_i / R_i / Theta(n) denotations, the
   ambient theory they satisfy, and Definable are NOT constructed. The
   theorem `embeds_not_enough` pins down exactly why: a STRICT alphabet
   expansion that preserves all old names but adds NO diagonal gain leaves
   RR unchanged. So the real chain needs the Rayo diagonalisation
   existence lemma (G2 / DiagonalGain3), which is precisely the unproved
   part. STATUS.md's 15 assertion grades are unchanged; #9 is NOT upgraded.

   NO axioms, NO large cardinals, NO holes. -/

import F1_EnumExact
import F2_Nam
import F3_Lambda123
import F3_Lambda23Sem
import F3_Monotonicity

namespace F3LambdaChain

open F2Nam

abbrev Formula3 := F3Lambda123.Formula3

-- Three concrete semantics on the Lambda_3 alphabet, each adding exactly
-- one Rayo-style gain over the previous layer's named fragment.
def satA : Formula3 → Nat → Prop := fun p m => p = [] ∧ m = 3

def satB : Formula3 → Nat → Prop := fun p m =>
  (p = [] ∧ m = 3) ∨
  (p = [F3Lambda123.Sym3.sig2 (F3Lambda123.Sym2.const 0)] ∧ m = 7)

def satC : Formula3 → Nat → Prop := fun p m =>
  (p = [] ∧ m = 3) ∨
  (p = [F3Lambda123.Sym3.sig2 (F3Lambda123.Sym2.const 0)] ∧ m = 7) ∨
  (p = [F3Lambda123.Sym3.theta 0] ∧ m = 11)

def pConst : Formula3 := [F3Lambda123.Sym3.sig2 (F3Lambda123.Sym2.const 0)]
def pTheta : Formula3 := [F3Lambda123.Sym3.theta 0]

-- The two gains really are within a budget of 1 symbol weight.
theorem size3_pConst : F3Lambda123.size3 pConst = 1 := by
  native_decide

theorem size3_pTheta : F3Lambda123.size3 pTheta = 1 := by
  native_decide

-- (1) Preserving unique names across the two expansions.
theorem satAB_preserves (p : Formula3) (m : Nat) :
    F3Lambda23Sem.UniqueNames3 satA p m →
    F3Lambda23Sem.UniqueNames3 satB p m := by
  intro hu
  rcases hu with ⟨hsat, huniq⟩
  rcases hsat with ⟨rfl, rfl⟩
  constructor
  · left; exact ⟨rfl, rfl⟩
  · intro m' hm'
    rcases hm' with h | h
    · exact h.2
    · simp [pConst] at h

theorem satBC_preserves (p : Formula3) (m : Nat) :
    F3Lambda23Sem.UniqueNames3 satB p m →
    F3Lambda23Sem.UniqueNames3 satC p m := by
  intro hu
  rcases hu with ⟨hsat, huniq⟩
  constructor
  · rcases hsat with h | h
    · left; exact h
    · right; left; exact h
  · intro m' hm'
    have hpne : p ≠ pTheta := by
      rcases hsat with h | h
      · rw [h.1]; simp [pTheta]
      · rw [h.1]; simp [pConst, pTheta]
    rcases hm' with h | h | h
    · exact huniq m' (Or.inl h)
    · exact huniq m' (Or.inr h)
    · exfalso; exact hpne h.1

-- (2) Name-set inclusion chain, with NO budget shift.
theorem namList3_AB (n : Nat) :
    ∀ m, m ∈ F3Lambda23Sem.namList3 satA n →
         m ∈ F3Lambda23Sem.namList3 satB n := by
  intro m hm
  rcases (F3Lambda23Sem.namList3_exact satA n m).1 hm with ⟨p, hlen, hu⟩
  exact (F3Lambda23Sem.namList3_exact satB n m).2
    ⟨p, hlen, satAB_preserves p m hu⟩

theorem namList3_BC (n : Nat) :
    ∀ m, m ∈ F3Lambda23Sem.namList3 satB n →
         m ∈ F3Lambda23Sem.namList3 satC n := by
  intro m hm
  rcases (F3Lambda23Sem.namList3_exact satB n m).1 hm with ⟨p, hlen, hu⟩
  exact (F3Lambda23Sem.namList3_exact satC n m).2
    ⟨p, hlen, satBC_preserves p m hu⟩

theorem RR3_AB_non_strict (n : Nat) :
    F3Lambda23Sem.RR3 satA n ≤ F3Lambda23Sem.RR3 satB n := by
  have hle := F3Monotonicity.listMax_mono_of_subset
                (F3Lambda23Sem.namList3 satA n)
                (F3Lambda23Sem.namList3 satB n) (namList3_AB n)
  simp [F3Lambda23Sem.RR3]
  omega

theorem RR3_BC_non_strict (n : Nat) :
    F3Lambda23Sem.RR3 satB n ≤ F3Lambda23Sem.RR3 satC n := by
  have hle := F3Monotonicity.listMax_mono_of_subset
                (F3Lambda23Sem.namList3 satB n)
                (F3Lambda23Sem.namList3 satC n) (namList3_BC n)
  simp [F3Lambda23Sem.RR3]
  omega

-- (3) Exact maxima. Every named number is pinned down by the concrete
-- semantics, so listMax is computed by two inequalities, not by #eval.
theorem satA_all_eq_three (n : Nat) :
    ∀ m, m ∈ F3Lambda23Sem.namList3 satA n → m = 3 := by
  intro m hm
  rcases (F3Lambda23Sem.namList3_exact satA n m).1 hm with ⟨p, hlen, hu⟩
  exact hu.1.2

theorem three_in_A (n : Nat) : 3 ∈ F3Lambda23Sem.namList3 satA n := by
  apply (F3Lambda23Sem.namList3_exact satA n 3).2
  refine ⟨[], by simp [F3Lambda123.size3], ?_⟩
  exact ⟨by simp [satA], by intro m' h'; exact h'.2⟩

theorem listMax_A (n : Nat) : listMax (F3Lambda23Sem.namList3 satA n) = 3 := by
  have hle : listMax (F3Lambda23Sem.namList3 satA n) ≤ 3 := by
    have h := listMax_le_pred (F3Lambda23Sem.namList3 satA n) 4 (by
      intro m hm
      rw [satA_all_eq_three n m hm]
      omega)
    omega
  have hge := le_listMax (F3Lambda23Sem.namList3 satA n) 3 (three_in_A n)
  omega

theorem satB_all_le_seven (n : Nat) :
    ∀ m, m ∈ F3Lambda23Sem.namList3 satB n → m < 8 := by
  intro m hm
  rcases (F3Lambda23Sem.namList3_exact satB n m).1 hm with ⟨p, hlen, hu⟩
  rcases hu.1 with h | h
  · omega
  · omega

theorem seven_in_B (n : Nat) (hn : 1 ≤ n) :
    7 ∈ F3Lambda23Sem.namList3 satB n := by
  apply (F3Lambda23Sem.namList3_exact satB n 7).2
  refine ⟨pConst, by rw [size3_pConst]; omega, ?_⟩
  constructor
  · right; exact ⟨rfl, rfl⟩
  · intro m' hm'
    rcases hm' with h | h
    · simp [pConst] at h
    · exact h.2

theorem listMax_B (n : Nat) (hn : 1 ≤ n) :
    listMax (F3Lambda23Sem.namList3 satB n) = 7 := by
  have hle : listMax (F3Lambda23Sem.namList3 satB n) ≤ 7 := by
    have h := listMax_le_pred (F3Lambda23Sem.namList3 satB n) 8
                (satB_all_le_seven n)
    omega
  have hge := le_listMax (F3Lambda23Sem.namList3 satB n) 7 (seven_in_B n hn)
  omega

theorem satC_all_le_eleven (n : Nat) :
    ∀ m, m ∈ F3Lambda23Sem.namList3 satC n → m < 12 := by
  intro m hm
  rcases (F3Lambda23Sem.namList3_exact satC n m).1 hm with ⟨p, hlen, hu⟩
  rcases hu.1 with h | h | h
  · omega
  · omega
  · omega

theorem eleven_in_C (n : Nat) (hn : 1 ≤ n) :
    11 ∈ F3Lambda23Sem.namList3 satC n := by
  apply (F3Lambda23Sem.namList3_exact satC n 11).2
  refine ⟨pTheta, by rw [size3_pTheta]; omega, ?_⟩
  constructor
  · right; right; exact ⟨rfl, rfl⟩
  · intro m' hm'
    rcases hm' with h | h | h
    · simp [pTheta] at h
    · simp [pConst, pTheta] at h
    · exact h.2

theorem listMax_C (n : Nat) (hn : 1 ≤ n) :
    listMax (F3Lambda23Sem.namList3 satC n) = 11 := by
  have hle : listMax (F3Lambda23Sem.namList3 satC n) ≤ 11 := by
    have h := listMax_le_pred (F3Lambda23Sem.namList3 satC n) 12
                (satC_all_le_eleven n)
    omega
  have hge := le_listMax (F3Lambda23Sem.namList3 satC n) 11 (eleven_in_C n hn)
  omega

-- (4) THE STRICT CHAIN, fully constructive, no parameters.
theorem RR3_A_eq (n : Nat) : F3Lambda23Sem.RR3 satA n = 4 := by
  simp [F3Lambda23Sem.RR3, listMax_A n]

theorem RR3_B_eq (n : Nat) (hn : 1 ≤ n) : F3Lambda23Sem.RR3 satB n = 8 := by
  simp [F3Lambda23Sem.RR3, listMax_B n hn]

theorem RR3_C_eq (n : Nat) (hn : 1 ≤ n) : F3Lambda23Sem.RR3 satC n = 12 := by
  simp [F3Lambda23Sem.RR3, listMax_C n hn]

theorem strict_chain (n : Nat) (hn : 1 ≤ n) :
    F3Lambda23Sem.RR3 satA n < F3Lambda23Sem.RR3 satB n ∧
    F3Lambda23Sem.RR3 satB n < F3Lambda23Sem.RR3 satC n := by
  rw [RR3_A_eq n, RR3_B_eq n hn, RR3_C_eq n hn]
  omega

-- The common 10^100 budget of DEFINITION.md section 4 certainly satisfies
-- 1 <= n, so the chain instantiates there without evaluating the numeral.
theorem strict_chain_at_layerBudget :
    F3Lambda23Sem.RR3 satA F3Lambda23Sem.layerBudget <
    F3Lambda23Sem.RR3 satB F3Lambda23Sem.layerBudget ∧
    F3Lambda23Sem.RR3 satB F3Lambda23Sem.layerBudget <
    F3Lambda23Sem.RR3 satC F3Lambda23Sem.layerBudget := by
  apply strict_chain
  native_decide

-- (5) WHY THE REAL CHAIN IS NOT FREE. A STRICT alphabet expansion that
-- preserves every old name but supplies NO diagonal gain leaves RR exactly
-- unchanged. This pins down that "language strictly expands" alone is
-- insufficient; the Rayo diagonalisation existence lemma is the missing
-- ingredient (G2 / DiagonalGain3), not the syntactic chain.
def satB_noGain : Formula3 → Nat → Prop := fun p m =>
  (p = [] ∨ p = pTheta) ∧ m = 3

theorem satB_noGain_preserves (p : Formula3) (m : Nat) :
    F3Lambda23Sem.UniqueNames3 satA p m →
    F3Lambda23Sem.UniqueNames3 satB_noGain p m := by
  intro hu
  rcases hu with ⟨hsat, _⟩
  rcases hsat with ⟨rfl, rfl⟩
  exact ⟨⟨by simp [satB_noGain], rfl⟩,
         by intro m' h'; exact h'.2⟩

theorem satB_noGain_all_eq_three (n : Nat) :
    ∀ m, m ∈ F3Lambda23Sem.namList3 satB_noGain n → m = 3 := by
  intro m hm
  rcases (F3Lambda23Sem.namList3_exact satB_noGain n m).1 hm with ⟨p, hlen, hu⟩
  exact hu.1.2

theorem three_in_noGain (n : Nat) :
    3 ∈ F3Lambda23Sem.namList3 satB_noGain n := by
  apply (F3Lambda23Sem.namList3_exact satB_noGain n 3).2
  refine ⟨[], by simp [F3Lambda123.size3], ?_⟩
  exact ⟨⟨by simp [satB_noGain], rfl⟩,
         by intro m' h'; exact h'.2⟩

theorem listMax_noGain (n : Nat) :
    listMax (F3Lambda23Sem.namList3 satB_noGain n) = 3 := by
  have hle : listMax (F3Lambda23Sem.namList3 satB_noGain n) ≤ 3 := by
    have h := listMax_le_pred (F3Lambda23Sem.namList3 satB_noGain n) 4 (by
      intro m hm
      rw [satB_noGain_all_eq_three n m hm]
      omega)
    omega
  have hge := le_listMax (F3Lambda23Sem.namList3 satB_noGain n) 3
                (three_in_noGain n)
  omega

theorem embeds_not_enough (n : Nat) :
    ∃ (s s' : Formula3 → Nat → Prop),
      (∀ p m, F3Lambda23Sem.UniqueNames3 s p m →
              F3Lambda23Sem.UniqueNames3 s' p m) ∧
      (∃ p, p ≠ [] ∧ s' p 3 ∧ ¬ s p 3) ∧
      F3Lambda23Sem.RR3 s n = F3Lambda23Sem.RR3 s' n := by
  refine ⟨satA, satB_noGain, satB_noGain_preserves, ?_, ?_⟩
  · refine ⟨pTheta, ?_, ?_, ?_⟩
    · simp [pTheta]
    · simp [satB_noGain, pTheta]
    · simp [satA, pTheta]
  · simp [F3Lambda23Sem.RR3, listMax_A n, listMax_noGain n]

end F3LambdaChain
