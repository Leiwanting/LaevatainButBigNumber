/- F3_Monotonicity.lean -- Stage F3 (A-grade monotonicity, combinatorial half)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 ("each layer contains the previous
   as an interpretable fragment ... language strictly expands => diagonalisation
   monotonicity") and section 7(a); serves STATUS.md #6, #7, #8 (grade A).

   MACHINE-CHECKED HERE (the combinatorial half):
     - NamingExpansion: expanded semantics preserves unique naming.
     - namList_mono / RR_mono: RR cannot decrease under such an expansion.
     - DiagonalGain: a new name reaching past the old maximum.
     - RR_strict_of_gain / hierarchy_step_strict: RR strictly increases.
     - toy_gain: the strictness theorem is not vacuous.

   NOT PROVED (the two remaining gaps; #6/#7/#8 STAY at grade A):
     (G1) NamingExpansion is NOT automatic for the oracle substitution
          satStr M f -> satStr M (RR f): changing the graph of O_f can change
          what old formulas name. DEFINITION.md §4's "interpretable fragment"
          needs its own formalisation; F2_Sat.Model keeps the ambient theory
          opaque, so this cannot be discharged here.
     (G2) DiagonalGain for the REAL Sat_f is the Rayo diagonalisation lemma;
          it needs a concrete model of V plus an object-language encoding of
          the satisfaction relation. Neither is in this repo.
   STATUS.md's 15 assertion grades are unchanged. NO new axioms, NO large
   cardinals. -/

import F1_EnumExact
import F2_RR
import F3_Hierarchy

namespace F3Monotonicity

open F2Nam

-- Semantic expansion: everything uniquely named before is still uniquely
-- named after. This is the formal counterpart of "the previous layer is an
-- interpretable fragment of the next one" (DEFINITION.md §4).
def NamingExpansion (sat sat' : Formula → Nat → Prop) : Prop :=
  ∀ phi m, UniqueNames sat phi m → UniqueNames sat' phi m

theorem namingExpansion_refl (sat : Formula → Nat → Prop) :
    NamingExpansion sat sat := by
  intro phi m h
  exact h

-- (1) The finite name set cannot lose elements.
theorem namList_mono (sat sat' : Formula → Nat → Prop) (n : Nat)
    (h : NamingExpansion sat sat') :
    ∀ m, m ∈ namList sat n → m ∈ namList sat' n := by
  intro m hm
  rw [namList_exact] at hm ⊢
  rcases hm with ⟨phi, hlen, hu⟩
  exact ⟨phi, hlen, h phi m hu⟩

theorem listMax_mono_of_subset (l l' : List Nat)
    (h : ∀ m, m ∈ l → m ∈ l') : listMax l ≤ listMax l' := by
  induction l with
  | nil => simp [listMax]
  | cons a t ih =>
      simp [listMax, Nat.max_le]
      constructor
      · exact le_listMax l' a (h a (by simp))
      · apply ih
        intro m hm
        exact h m (by simp [hm])

-- RR is non-decreasing: the combinatorial half of "language expansion =>
-- diagonalisation monotonicity".
theorem RR_mono (sat sat' : Formula → Nat → Prop) (n : Nat)
    (h : NamingExpansion sat sat') : RR sat n ≤ RR sat' n := by
  have hle := listMax_mono_of_subset (namList sat n) (namList sat' n)
                (namList_mono sat sat' n h)
  unfold RR
  omega

-- (2) The precise A-grade gap: a NEW well-formed formula of budget n that
-- names a number strictly above the old maximum. This is exactly the Rayo
-- diagonalisation existence lemma, stated as an interface.
def DiagonalGain (sat sat' : Formula → Nat → Prop) (n : Nat) : Prop :=
  ∃ (phi : Formula) (m : Nat),
    size phi ≤ n ∧ UniqueNames sat' phi m ∧ listMax (namList sat n) < m

-- Note: strictness does NOT need NamingExpansion (only the new name and
-- le_listMax do); the argument is kept so the theorem is stated under the
-- same "language expansion" hypothesis as RR_mono.
theorem RR_strict_of_gain (sat sat' : Formula → Nat → Prop) (n : Nat)
    (_h : NamingExpansion sat sat') (g : DiagonalGain sat sat' n) :
    RR sat n < RR sat' n := by
  rcases g with ⟨phi, m, hlen, hu, hbig⟩
  have hm' : m ∈ namList sat' n := (namList_exact sat' n m).2 ⟨phi, hlen, hu⟩
  have hle : m ≤ listMax (namList sat' n) := le_listMax _ m hm'
  unfold RR
  omega

-- Aim exactly at STATUS.md #6: one R_k -> R_{k+1} hierarchy step.
theorem Rk_step_eq (M : F2Sat.Model) (k n : Nat) :
    F3Hierarchy.Rk M (k + 1) n =
      RR (F2Sat.satStr M (F3Hierarchy.Rk M k)) n := by
  simp [F3Hierarchy.Rk, F3Hierarchy.RRf, F2RR.rr]

theorem hierarchy_step_strict (M : F2Sat.Model) (k n : Nat)
    (hmono : NamingExpansion (F2Sat.satStr M (F3Hierarchy.Rk M k))
                             (F2Sat.satStr M (F3Hierarchy.RRf M (F3Hierarchy.Rk M k))))
    (g : DiagonalGain (F2Sat.satStr M (F3Hierarchy.Rk M k))
                      (F2Sat.satStr M (F3Hierarchy.RRf M (F3Hierarchy.Rk M k))) n) :
    RR (F2Sat.satStr M (F3Hierarchy.Rk M k)) n <
    RR (F2Sat.satStr M (F3Hierarchy.RRf M (F3Hierarchy.Rk M k))) n :=
  RR_strict_of_gain _ _ n hmono g

-- Sanity check (NOT a proof of #6): DiagonalGain is satisfiable in a toy
-- semantics, so RR_strict_of_gain is not vacuous. The toy does NOT model
-- the real Sat_f; it only shows the strictness theorem has content.
def toyEmpty : Formula → Nat → Prop := fun _ _ => False
def toyOne : Formula → Nat → Prop := fun phi m => phi = [] ∧ m = 1

theorem toy_expansion : NamingExpansion toyEmpty toyOne := by
  intro phi m h
  exfalso
  exact h.1

theorem listMax_eq_zero_of_no_mem (l : List Nat) (h : ∀ m, m ∉ l) :
    listMax l = 0 := by
  cases l with
  | nil => rfl
  | cons a t =>
      exfalso
      exact h a (by simp)

theorem toy_gain (n : Nat) : DiagonalGain toyEmpty toyOne n := by
  refine ⟨[], 1, ?_, ?_, ?_⟩
  · simp [size]
  · unfold UniqueNames toyOne
    constructor
    · simp
    · intro m' hm'
      exact hm'.2
  · have hno : ∀ m, m ∉ namList toyEmpty n := by
      intro m hm
      have h := (namList_exact toyEmpty n m).1 hm
      rcases h with ⟨phi, hlen, hu⟩
      simpa [toyEmpty] using hu.1
    rw [listMax_eq_zero_of_no_mem _ hno]
    omega

theorem toy_strict (n : Nat) : RR toyEmpty n < RR toyOne n :=
  RR_strict_of_gain toyEmpty toyOne n toy_expansion (toy_gain n)

-- G1 made checkable: oracle substitution does NOT automatically preserve
-- unique naming. MECHANISTIC counterexample: f -> g is an arbitrary oracle
-- change, not literally f -> RR f; it exhibits the mechanism by which G1
-- can fail, so "interpretable fragment" (DEFINITION.md §4) needs its own
-- formalisation rather than being free.
def natModel : F2Sat.Model where
  D := Nat
  mem := fun _ _ => False
  eq := fun a b => a = b
  natEmb := fun n => n

def phiOracle : Formula := F2Sat.encode (F2Sat.Form.oracle 0 1)

def fOnly3 : Nat → Nat := fun n => if n = 3 then 0 else 1
def gAll0 : Nat → Nat := fun _ => 0

theorem satStr_fOnly3 (m : Nat) :
    F2Sat.satStr natModel fOnly3 phiOracle m ↔ m = 3 := by
  simp [F2Sat.satStr, F2Sat.decodeForm_encode, phiOracle,
        F2Sat.satAt, F2Sat.sat, F2Sat.assignOf, natModel, fOnly3]

theorem satStr_gAll0 (m : Nat) :
    F2Sat.satStr natModel gAll0 phiOracle m ↔ True := by
  simp [F2Sat.satStr, F2Sat.decodeForm_encode, phiOracle,
        F2Sat.satAt, F2Sat.sat, F2Sat.assignOf, natModel, gAll0]

theorem g1_not_automatic :
    ¬ NamingExpansion (F2Sat.satStr natModel fOnly3)
                      (F2Sat.satStr natModel gAll0) := by
  intro h
  have hu : UniqueNames (F2Sat.satStr natModel fOnly3) phiOracle 3 := by
    unfold UniqueNames
    constructor
    · exact (satStr_fOnly3 3).2 rfl
    · intro m' hm'
      exact (satStr_fOnly3 m').1 hm'
  have hu' := h phiOracle 3 hu
  have h4 : F2Sat.satStr natModel gAll0 phiOracle 4 := (satStr_gAll0 4).2 True.intro
  have h43 : 4 = 3 := hu'.2 4 h4
  omega

end F3Monotonicity
