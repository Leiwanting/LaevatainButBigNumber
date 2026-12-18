/- F4_AdequateInstance.lean -- A REAL AdequateStep inhabitant on the
   non-degenerate natModel, for the concrete f := fun _ => 0.

   Corresponds to DEFINITION.md sections 1-4; STATUS.md #6/#7/#8 (A);
   stages F2/F3/F4. Uses the REAL F2Sat.satStr and the REAL
   F3Hierarchy.RRf step -- NOT toy semantics.

   WHAT IS NEW (machine-checked, bare Lean 4.20.0, NO axioms, NO sorry):

   (1) A genuine SELF-AUTOMORPHISM theorem for the real satStr:
     - swapNonzero m m' swaps two NONZERO naturals, fixes 0, is involutive
       (hence bijective).
     - sat_swap: sat natModel const0 p (swap ∘ s) <-> sat natModel const0 p s,
       by structural induction on the REAL Form AST (mem / eq / not / and /
       ex / oracle). The oracle clause for const0 reduces to "s j = 0",
       which the swap preserves.
     - satAt_swap / satStr_swap: satisfaction of the REAL satStr is
       invariant under swapping the named number m with any m' != 0.
     - const0_uniqueNames_zero: the ONLY number uniquely named by
       satStr natModel const0 is 0. This is a real semantic theorem about
       the actual checker, not a parameter.

   (2) CONCRETE AdequateStep (the G1' + G2 combo), INHABITED BY PROOFS:
     - const0_listMax_zero: listMax (namList (satStr natModel const0) n) = 0.
     - const0_interp : Interpretation (satStr natModel const0)
         (satStr natModel (RRf natModel const0)) 6, with a CONSTANT
         translation to encode (Form.eq 0 1) (naming 0, oracle-free),
         preserves proved via const0_uniqueNames_zero, bound by size = 6.
     - const0_gain : for EVERY budget n, DiagonalGainVia ... n 6, witness
         encode (Form.oracle 1 0) naming 1 > 0.
     - const0_adequate : AdequateStep natModel const0 6. This closes BOTH
       G1' and G2 on a REAL non-degenerate satStr / REAL RRf step.
     - const0_G1Closed: G1Closed natModel const0 6 (G1' on a non-degenerate
       real model, upgrading last round's degenerate-only closure).
     - const0_step_strict: for EVERY n, the NON-CONDITIONAL strict hierarchy
       inequality RR(sat_const0, n) < RR(sat_{RRf const0}, n + 6), obtained
       by instantiating F3Adequate.step_strict_of_adequate. Last round only
       had n = 0 with no Interpretation / AdequateStep consumed.

   HONESTY BOUNDARY: the instance is for the single concrete f = const0,
   not for the actual hierarchy functions Rk natModel j. r0_not_const0
   checks Rk natModel 0 = id != const0, so chain_strict /
   rayo_lt_L_of_adequate are NOT instantiated here, and the budget shift
   K = 6 is NOT eliminated. TGSpec (GU) is still not inhabited; ZFC cannot
   prove GU (Goedel II) and this directory forbids large cardinal
   assumptions. STATUS.md #10 stays P, #13 stays U, #6/#7/#8 stay A;
   the 15 grades are unchanged. -/

import F4_ConcreteStep
import F3_Adequate

namespace F4AdequateInstance

open F2Sat
open F2Nam
open F2RR
open F3Hierarchy
open F3Interpretation
open F3Monotonicity
open F4ConcreteStep

def const0 : Nat → Nat := fun _ => 0

-- ======================================================================
-- (1) A genuine automorphism theorem for the real satStr.
-- ======================================================================

def swapNonzero (m m' : Nat) : Nat → Nat :=
  fun v => if v = m then m' else if v = m' then m else v

theorem swapNonzero_involutive (m m' : Nat)
    (_hm : m ≠ 0) (_hm' : m' ≠ 0) :
    ∀ v, swapNonzero m m' (swapNonzero m m' v) = v := by
  intro v
  by_cases h1 : v = m
  · by_cases hmm : m' = m
    · simp [swapNonzero, h1, hmm] <;> omega
    · simp [swapNonzero, h1, hmm]
  · by_cases h3 : v = m'
    · simp [swapNonzero, h1, h3]
    · simp [swapNonzero, h1, h3]

theorem swapNonzero_zero (m m' : Nat) (hm : m ≠ 0) (hm' : m' ≠ 0) :
    swapNonzero m m' 0 = 0 := by
  unfold swapNonzero
  by_cases h1 : 0 = m <;> by_cases h2 : 0 = m' <;>
    simp [h1, h2] <;> omega

theorem swapNonzero_apply_m (m m' : Nat) (_hm : m ≠ 0) :
    swapNonzero m m' m = m' := by
  unfold swapNonzero
  simp

-- The core theorem: the REAL satisfaction relation is invariant under
-- any nonzero-preserving swap of the domain.
theorem sat_swap (m m' : Nat) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (p : F2Sat.Form) :
    ∀ s, F2Sat.sat F3Monotonicity.natModel const0 p
          (fun i => swapNonzero m m' (s i)) ↔
        F2Sat.sat F3Monotonicity.natModel const0 p s := by
  induction p with
  | mem i j =>
      intro s
      simp [F2Sat.sat, F3Monotonicity.natModel]
  | eq i j =>
      intro s
      simp only [F2Sat.sat, F3Monotonicity.natModel]
      constructor
      · intro h
        have h' := congrArg (swapNonzero m m') h
        simpa [swapNonzero_involutive m m' hm hm'] using h'
      · intro h
        exact congrArg (swapNonzero m m') h
  | not q ih =>
      intro s
      simp only [F2Sat.sat]
      exact not_congr (ih s)
  | and q r ihq ihr =>
      intro s
      simp only [F2Sat.sat]
      exact and_congr (ihq s) (ihr s)
  | ex i q ih =>
      intro s
      simp only [F2Sat.sat]
      let sw := swapNonzero m m'
      constructor
      · rintro ⟨x, hx⟩
        let t := F2Sat.upd F3Monotonicity.natModel s i (sw x)
        have heq : (fun j => sw (t j)) =
              F2Sat.upd F3Monotonicity.natModel (fun j => sw (s j)) i x := by
          funext j
          dsimp [t, sw, F2Sat.upd]
          by_cases hj : j = i
          · simp [hj, swapNonzero_involutive m m' hm hm']
          · simp [hj]
        rw [← heq] at hx
        exact ⟨sw x, (ih t).1 hx⟩
      · rintro ⟨x, hx⟩
        let t := F2Sat.upd F3Monotonicity.natModel s i x
        have heq : F2Sat.upd F3Monotonicity.natModel
              (fun j => sw (s j)) i (sw x) = (fun j => sw (t j)) := by
          funext j
          dsimp [t, sw, F2Sat.upd]
          by_cases hj : j = i
          · simp [hj]
          · simp [hj]
        refine ⟨sw x, ?_⟩
        rw [heq]
        exact (ih t).2 hx
  | oracle i j =>
      intro s
      simp only [F2Sat.sat, F3Monotonicity.natModel, const0]
      constructor
      · rintro ⟨a, b, ha, hb, hf⟩
        have hb0 : b = 0 := by omega
        have hsw : swapNonzero m m' (s j) = 0 := by rw [hb, hb0]
        have h' := congrArg (swapNonzero m m') hsw
        have hsj0 : s j = (0 : Nat) := by
          simpa [swapNonzero_involutive m m' hm hm',
                 swapNonzero_zero m m' hm hm'] using h'
        exact ⟨s i, 0, rfl, hsj0, rfl⟩
      · rintro ⟨a, b, ha, hb, hf⟩
        have hb0 : b = 0 := by omega
        have hsj0 : s j = (0 : Nat) := by rw [hb, hb0]
        refine ⟨swapNonzero m m' (s i), 0, rfl, ?_, rfl⟩
        rw [hsj0, swapNonzero_zero m m' hm hm']

theorem assignOf_swap (m m' : Nat) (hm : m ≠ 0) (hm' : m' ≠ 0) :
    (fun i => swapNonzero m m' (F2Sat.assignOf F3Monotonicity.natModel m i)) =
      F2Sat.assignOf F3Monotonicity.natModel m' := by
  funext i
  by_cases hi : i = 0
  · simp [hi, F2Sat.assignOf, F3Monotonicity.natModel,
          swapNonzero_apply_m m m' hm]
  · simp [hi, F2Sat.assignOf, F3Monotonicity.natModel,
          swapNonzero_zero m m' hm hm']

theorem satAt_swap (m m' : Nat) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (p : F2Sat.Form) :
    F2Sat.satAt F3Monotonicity.natModel const0 p m ↔
      F2Sat.satAt F3Monotonicity.natModel const0 p m' := by
  simp only [F2Sat.satAt]
  rw [← assignOf_swap m m' hm hm']
  exact (sat_swap m m' hm hm' p _).symm

-- The REAL satStr is invariant under swapping the named number with
-- any other nonzero number.
theorem satStr_swap (phi : Formula) (m m' : Nat)
    (hm : m ≠ 0) (hm' : m' ≠ 0) :
    F2Sat.satStr F3Monotonicity.natModel const0 phi m ↔
      F2Sat.satStr F3Monotonicity.natModel const0 phi m' := by
  unfold F2Sat.satStr
  cases h : F2Sat.decodeForm phi with
  | none => simp [h]
  | some p =>
      simp [h]
      exact satAt_swap m m' hm hm' p

-- Hence the ONLY uniquely named number under const0 is 0.
theorem const0_uniqueNames_zero (phi : Formula) (m : Nat)
    (hu : F2Nam.UniqueNames
      (F2Sat.satStr F3Monotonicity.natModel const0) phi m) : m = 0 := by
  by_cases hm0 : m = 0
  · exact hm0
  have hnext : F2Sat.satStr F3Monotonicity.natModel const0 phi (m + 1) :=
    (satStr_swap phi m (m + 1) hm0 (by omega)).1 hu.1
  have heq := hu.2 (m + 1) hnext
  omega

-- ======================================================================
-- (2) Concrete AdequateStep on the REAL hierarchy step.
-- ======================================================================

theorem listMax_eq_zero_of_all_eq_zero (l : List Nat)
    (h : ∀ x ∈ l, x = 0) : F2Nam.listMax l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [F2Nam.listMax]
      have ha : a = 0 := h a (by simp)
      have ht : ∀ x ∈ t, x = 0 := by
        intro x hx
        exact h x (by simp [hx])
      rw [ha, ih ht]
      simp

theorem const0_namList_all_zero (n : Nat) :
    ∀ x ∈ F2Nam.namList (F2Sat.satStr F3Monotonicity.natModel const0) n,
      x = 0 := by
  intro x hx
  rcases (F2Nam.namList_exact _ n x).1 hx with ⟨phi, hlen, hu⟩
  exact const0_uniqueNames_zero phi x hu

theorem const0_listMax_zero (n : Nat) :
    F2Nam.listMax
      (F2Nam.namList (F2Sat.satStr F3Monotonicity.natModel const0) n) = 0 :=
  listMax_eq_zero_of_all_eq_zero _ (const0_namList_all_zero n)

-- The oracle-free formula eq(x_0, x_1) uniquely names 0 under ANY oracle.
def eqZeroPhi : Formula := F2Sat.encode (F2Sat.Form.eq 0 1)

theorem eqZeroPhi_size : size eqZeroPhi = 6 := by
  native_decide

theorem eqZeroPhi_unique (g : Nat → Nat) :
    F2Nam.UniqueNames (F2Sat.satStr F3Monotonicity.natModel g) eqZeroPhi 0 := by
  constructor
  · unfold eqZeroPhi
    rw [F2Sat.satStr_encode]
    simp [F2Sat.satAt, F2Sat.sat, F2Sat.assignOf, F3Monotonicity.natModel]
  · intro m' hm'
    unfold eqZeroPhi at hm'
    have h := (F2Sat.satStr_encode F3Monotonicity.natModel g
                (F2Sat.Form.eq 0 1) m').1 hm'
    simpa [F2Sat.satAt, F2Sat.sat, F2Sat.assignOf,
           F3Monotonicity.natModel] using h

-- INTERPRETATION (G1') on the REAL non-degenerate step, K = 6.
def const0_interp : F3Interpretation.Interpretation
    (F2Sat.satStr F3Monotonicity.natModel const0)
    (F2Sat.satStr F3Monotonicity.natModel
      (F3Hierarchy.RRf F3Monotonicity.natModel const0)) 6 where
  tr := fun _ => eqZeroPhi
  preserves := by
    intro phi m hu
    have hm : m = 0 := const0_uniqueNames_zero phi m hu
    subst m
    exact eqZeroPhi_unique _
  bound := by
    intro phi
    rw [eqZeroPhi_size]
    omega

-- GAIN (G2) on the REAL step, for EVERY budget n.
theorem const0_gain (n : Nat) :
    F3Interpretation.DiagonalGainVia
      (F2Sat.satStr F3Monotonicity.natModel const0)
      (F2Sat.satStr F3Monotonicity.natModel
        (F3Hierarchy.RRf F3Monotonicity.natModel const0)) n 6 := by
  refine ⟨F4ConcreteStep.gOraclePhi, 1, ?_, ?_, ?_⟩
  · rw [F4ConcreteStep.gOraclePhi_size]
    omega
  · exact F4ConcreteStep.natModel_step_g_unique const0
  · rw [const0_listMax_zero]
    omega

-- THE CONCRETE AdequateStep: G1' + G2 closed together, by proofs.
def const0_adequate : F3Adequate.AdequateStep
    F3Monotonicity.natModel const0 6 where
  interp := const0_interp
  gain := const0_gain

theorem const0_G1Closed :
    F3Interpretation.G1Closed F3Monotonicity.natModel const0 6 :=
  F3Adequate.interp_of_adequate F3Monotonicity.natModel const0 6
    const0_adequate

-- NON-CONDITIONAL strict hierarchy inequality for EVERY budget n,
-- obtained by instantiating the previously conditional theorem.
theorem const0_step_strict (n : Nat) :
    F2Nam.RR (F2Sat.satStr F3Monotonicity.natModel const0) n <
      F2Nam.RR (F2Sat.satStr F3Monotonicity.natModel
        (F3Hierarchy.RRf F3Monotonicity.natModel const0)) (n + 6) :=
  F3Adequate.step_strict_of_adequate F3Monotonicity.natModel const0 6 n
    const0_adequate

-- Why chain_strict is NOT instantiated here: Rk M 0 = id, not const0.
theorem r0_not_const0 :
    F3Hierarchy.Rk F3Monotonicity.natModel 0 ≠ const0 := by
  intro h
  have := congrFun h 1
  simp [F3Hierarchy.Rk, const0] at this

end F4AdequateInstance
