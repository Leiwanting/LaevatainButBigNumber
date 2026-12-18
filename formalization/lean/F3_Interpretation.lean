/- F3_Interpretation.lean -- Stage F3 (G1: interpretable fragment)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 ("each layer contains the previous
   language/theory as an INTERPRETABLE FRAGMENT") and section 7(a); serves
   STATUS.md #6, #7, #8 (grade A).

   WHAT CHANGED vs F3_Monotonicity.lean:
   There, G1 was the demand for NamingExpansion (the OLD formula, verbatim,
   keeps uniquely naming) under the oracle substitution f -> RR f. The theorem
   g1_not_automatic shows that demand is NOT free. DEFINITION.md §4 does not
   actually say "verbatim"; it says " interpretable fragment". This file
   formalises that: an Interpretation is a translation tr : Formula -> Formula
   with a bounded size overhead K, such that unique naming is preserved by
   the TRANSLATED formula. NamingExpansion is exactly the tr = id, K = 0
   special case (interp_of_namingExpansion), which g1_not_automatic rules out
   for a bare oracle swap; the general interpretation is the real G1 target.

   MACHINE-CHECKED (the combinatorial half under an Interpretation):
     - namList_mono_via / RR_mono_via: RR sat n <= RR sat' (n+K)
     - DiagonalGainVia / RR_strict_via: strict inequality with a budget shift
     - interp_of_namingExpansion: unifies the previous round's interface
     - Rk_succ_eq_RRf: the new oracle IS R_{k+1}
     - hierarchy_step_strict_via: aimed at STATUS.md #6
     - toyInterp / toy_*: a NON-IDENTITY interpretation between DIFFERENT
       semantics, so the interface is not vacuous.

   REMAINING GAP (G1'): constructing an Interpretation for the REAL pair
     satStr M f  ->  satStr M (RRf M f)
   requires "the graph of the new oracle encodes the graph of the old one"
   plus an object-language definability argument. That is NOT proved here;
   F2_Sat.Model keeps the ambient theory opaque. Hence G1 is reduced from a
   vague phrase to a precise existence statement (G1Closed), not closed.
   STATUS.md's 15 assertion grades are unchanged. NO axioms, NO large
   cardinals. -/

import F1_EnumExact
import F2_RR
import F3_Hierarchy
import F3_Monotonicity

namespace F3Interpretation

open F2Nam

-- An interpretation of sat inside sat': translate a formula, keeping
-- unique naming, at a bounded extra symbol cost K.
structure Interpretation (sat sat' : Formula → Nat → Prop) (K : Nat) where
  tr : Formula → Formula
  preserves : ∀ phi m, UniqueNames sat phi m → UniqueNames sat' (tr phi) m
  bound : ∀ phi, size (tr phi) ≤ size phi + K

-- The previous round's NamingExpansion is exactly the identity
-- interpretation. This is why g1_not_automatic does NOT refute the general
-- interpretation: it only refutes this special case for a bare swap.
def interp_of_namingExpansion (sat sat' : Formula → Nat → Prop)
    (h : F3Monotonicity.NamingExpansion sat sat') :
    Interpretation sat sat' 0 where
  tr := fun phi => phi
  preserves := h
  bound := by
    intro phi
    simp

-- (1) Name set inclusion with a budget shift.
theorem namList_mono_via (sat sat' : Formula → Nat → Prop) (K n : Nat)
    (I : Interpretation sat sat' K) :
    ∀ m, m ∈ namList sat n → m ∈ namList sat' (n + K) := by
  intro m hm
  rw [namList_exact] at hm ⊢
  rcases hm with ⟨phi, hlen, hu⟩
  refine ⟨I.tr phi, ?_, I.preserves phi m hu⟩
  have hb := I.bound phi
  omega

theorem RR_mono_via (sat sat' : Formula → Nat → Prop) (K n : Nat)
    (I : Interpretation sat sat' K) : RR sat n ≤ RR sat' (n + K) := by
  have hle := F3Monotonicity.listMax_mono_of_subset
                (namList sat n) (namList sat' (n + K))
                (namList_mono_via sat sat' K n I)
  unfold RR
  omega

-- The identity interpretation recovers RR_mono, so nothing is lost.
theorem RR_mono_of_namingExpansion (sat sat' : Formula → Nat → Prop) (n : Nat)
    (h : F3Monotonicity.NamingExpansion sat sat') : RR sat n ≤ RR sat' n := by
  simpa using RR_mono_via sat sat' 0 n (interp_of_namingExpansion sat sat' h)

-- (2) Strictness: a new (translated-language) formula of budget n+K that
-- names a number above the OLD maximum. Note the gain is measured against
-- listMax (namList sat n), not against the new semantics' own max.
def DiagonalGainVia (sat sat' : Formula → Nat → Prop) (n K : Nat) : Prop :=
  ∃ (phi : Formula) (m : Nat),
    size phi ≤ n + K ∧ UniqueNames sat' phi m ∧ listMax (namList sat n) < m

-- As before, strictness itself does not consume I; it is kept so the
-- theorem is stated under the same interpretation hypothesis as RR_mono_via.
theorem RR_strict_via (sat sat' : Formula → Nat → Prop) (K n : Nat)
    (_I : Interpretation sat sat' K) (g : DiagonalGainVia sat sat' n K) :
    RR sat n < RR sat' (n + K) := by
  rcases g with ⟨phi, m, hlen, hu, hbig⟩
  have hm' : m ∈ namList sat' (n + K) := (namList_exact sat' (n + K) m).2 ⟨phi, hlen, hu⟩
  have hle : m ≤ listMax (namList sat' (n + K)) := le_listMax _ m hm'
  unfold RR
  omega

-- The new oracle really is R_{k+1}, so the pair below is the actual
-- hierarchy step, not a toy replacement.
theorem Rk_succ_eq_RRf (M : F2Sat.Model) (k n : Nat) :
    F3Hierarchy.Rk M (k + 1) n = F3Hierarchy.RRf M (F3Hierarchy.Rk M k) n := by
  simp [F3Hierarchy.Rk, F3Hierarchy.RRf]

-- G1 reduced to a precise existence statement. Closed only when someone
-- constructs this Interpretation for the real Sat_f.
def G1Closed (M : F2Sat.Model) (f : Nat → Nat) (K : Nat) : Prop :=
  Nonempty (Interpretation
    (F2Sat.satStr M f)
    (F2Sat.satStr M (F3Hierarchy.RRf M f)) K)

theorem hierarchy_step_mono_via (M : F2Sat.Model) (k K n : Nat)
    (g1 : G1Closed M (F3Hierarchy.Rk M k) K) :
    RR (F2Sat.satStr M (F3Hierarchy.Rk M k)) n ≤
    RR (F2Sat.satStr M (F3Hierarchy.RRf M (F3Hierarchy.Rk M k))) (n + K) := by
  rcases g1 with ⟨I⟩
  exact RR_mono_via _ _ K n I

-- Aimed at STATUS.md #6: R_k -> R_{k+1} strict step, from G1Closed + gain.
theorem hierarchy_step_strict_via (M : F2Sat.Model) (k K n : Nat)
    (g1 : G1Closed M (F3Hierarchy.Rk M k) K)
    (g2 : DiagonalGainVia
            (F2Sat.satStr M (F3Hierarchy.Rk M k))
            (F2Sat.satStr M (F3Hierarchy.RRf M (F3Hierarchy.Rk M k))) n K) :
    RR (F2Sat.satStr M (F3Hierarchy.Rk M k)) n <
    RR (F2Sat.satStr M (F3Hierarchy.RRf M (F3Hierarchy.Rk M k))) (n + K) := by
  rcases g1 with ⟨I⟩
  exact RR_strict_via _ _ K n I g2

-- A NON-IDENTITY interpretation between DIFFERENT semantics: the interface
-- is not vacuous and tr /= id. toyA names 3 via []; toyB names 3 via
-- [Sym.mem] and 7 via [Sym.eq]. This exhibits the translation mechanism but
-- is NOT a model of the real Sat_f.
def toyA : Formula → Nat → Prop := fun phi m => phi = [] ∧ m = 3
def toyB : Formula → Nat → Prop := fun phi m =>
  (phi = [Sym.mem] ∧ m = 3) ∨ (phi = [Sym.eq] ∧ m = 7)

def toyInterp : Interpretation toyA toyB 1 where
  tr := fun _ => [Sym.mem]
  preserves := by
    intro phi m hu
    dsimp [UniqueNames, toyA, toyB] at hu ⊢
    constructor
    · left
      exact ⟨rfl, hu.1.2⟩
    · intro m' hm'
      rcases hm' with h | h
      · omega
      · rcases h with ⟨hbad, _⟩
        simp at hbad
  bound := by
    intro phi
    simp [size, Sym.symSize]

theorem toyInterp_nontrivial : toyInterp.tr [Sym.eq] ≠ [Sym.eq] := by
  native_decide

theorem toy_namList_mono (n : Nat) :
    ∀ m, m ∈ namList toyA n → m ∈ namList toyB (n + 1) :=
  namList_mono_via toyA toyB 1 n toyInterp

theorem toy_RR_mono (n : Nat) : RR toyA n ≤ RR toyB (n + 1) :=
  RR_mono_via toyA toyB 1 n toyInterp

-- The FULL strictness chain (interpretation + diagonal gain) is realisable
-- in the toy, so hierarchy_step_strict_via's template is not vacuous.
-- This is a sanity check, NOT a proof of STATUS.md #6.
theorem toyA_namList_bound (n : Nat) : ∀ m, m ∈ namList toyA n → m < 7 := by
  intro m hm
  have h := (namList_exact toyA n m).1 hm
  rcases h with ⟨phi, hlen, hu⟩
  dsimp [UniqueNames, toyA] at hu
  omega

theorem toy_gain_via (n : Nat) : DiagonalGainVia toyA toyB n 1 := by
  refine ⟨[Sym.eq], 7, ?_, ?_, ?_⟩
  · simp [size, Sym.symSize]
  · dsimp [UniqueNames, toyB]
    constructor
    · right
      exact ⟨rfl, rfl⟩
    · intro m' hm'
      rcases hm' with h | h
      · rcases h with ⟨hbad, _⟩
        simp at hbad
      · omega
  · have hb := listMax_le_pred (namList toyA n) 7 (toyA_namList_bound n)
    omega

theorem toy_RR_strict_via (n : Nat) : RR toyA n < RR toyB (n + 1) :=
  RR_strict_via toyA toyB 1 n toyInterp (toy_gain_via n)

end F3Interpretation
