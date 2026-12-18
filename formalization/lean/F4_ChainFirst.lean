/- F4_ChainFirst.lean -- Instantiating the FIRST real hierarchy-chain step.

   Corresponds to DEFINITION.md sections 1-4; STATUS.md #6/#7/#8 (A);
   stages F2/F3/F4. Uses the REAL F2Sat.satStr and the REAL
   F3Hierarchy.Rk / RRf functions -- NOT toy semantics.

   WHAT IS NEW (machine-checked, bare Lean 4.20.0, NO axioms, NO sorry):

   - sat_swap_id: the same genuine self-automorphism theorem as
     F4AdequateInstance.sat_swap, but for the oracle f = id (which is
     exactly F3Hierarchy.Rk natModel 0). Under id the oracle clause is
     "s i = s j", which a nonzero-preserving swap also preserves.
   - id_uniqueNames_zero: the ONLY number uniquely named by
     satStr natModel (Rk natModel 0) is 0.
   - id_adequate : AdequateStep natModel (F3Hierarchy.Rk natModel 0) 6,
     INHABITED BY PROOFS (constant translation to eqZeroPhi, gain witnessed
     by encode (Form.oracle 1 0) naming 1, for EVERY budget n).
   - id_G1Closed: G1Closed at the first real hierarchy layer.
   - id_step_strict: RR(sat_{Rk0}, n) < RR(sat_{RRf Rk0}, n+6), every n.
   - chain_first_strict: an INSTANTIATION of F3Adequate.chain_strict at
     k = 0, giving for every n
       RR (satStr natModel (Rk natModel 0)) n <
       RR (satStr natModel (Rk natModel 1)) (n + 6).
     This is the Rayo -> R_2 step of STATUS.md #6 made
     NON-CONDITIONAL on the real hierarchy functions, not a toy semantics.

   HONESTY BOUNDARY: only k = 0 (one chain step) is instantiated;
   AdequateStep for Rk natModel j with j >= 1 is NOT constructed, so
   rayo_lt_L_of_adequate (9 steps, budget + 9*6) remains conditional and
   #6/#7/#8 stay A. The budget shift K = 6 is NOT eliminated (cf.
   budget_shift_necessary). TGSpec (GU) is still not inhabited; ZFC cannot
   prove GU (Goedel II) and this directory forbids large cardinal
   assumptions. STATUS.md #10 stays P, #13 stays U; the 15 grades are
   unchanged. -/

import F4_AdequateInstance
import F3_Adequate

namespace F4ChainFirst

open F2Sat
open F2Nam
open F2RR
open F3Hierarchy
open F3Interpretation
open F3Monotonicity
open F4ConcreteStep
open F4AdequateInstance

-- (1) Self-automorphism theorem for f = id = Rk natModel 0.
theorem sat_swap_id (m m' : Nat) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (p : F2Sat.Form) :
    ∀ s, F2Sat.sat F3Monotonicity.natModel id p
          (fun i => swapNonzero m m' (s i)) ↔
        F2Sat.sat F3Monotonicity.natModel id p s := by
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
      simp only [F2Sat.sat, F3Monotonicity.natModel, id_eq]
      constructor
      · rintro ⟨a, b, ha, hb, hf⟩
        have hsw : swapNonzero m m' (s i) = swapNonzero m m' (s j) := by
          omega
        have h' := congrArg (swapNonzero m m') hsw
        have hij : s i = s j := by
          simpa [swapNonzero_involutive m m' hm hm'] using h'
        exact ⟨s i, s j, rfl, rfl, hij⟩
      · rintro ⟨a, b, ha, hb, hf⟩
        have hij : s i = s j := by rw [ha, hb, hf]
        exact ⟨swapNonzero m m' (s i), swapNonzero m m' (s j),
               rfl, rfl, congrArg (swapNonzero m m') hij⟩

theorem satAt_swap_id (m m' : Nat) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (p : F2Sat.Form) :
    F2Sat.satAt F3Monotonicity.natModel id p m ↔
      F2Sat.satAt F3Monotonicity.natModel id p m' := by
  simp only [F2Sat.satAt]
  rw [← assignOf_swap m m' hm hm']
  exact (sat_swap_id m m' hm hm' p _).symm

theorem satStr_swap_id (phi : Formula) (m m' : Nat)
    (hm : m ≠ 0) (hm' : m' ≠ 0) :
    F2Sat.satStr F3Monotonicity.natModel id phi m ↔
      F2Sat.satStr F3Monotonicity.natModel id phi m' := by
  unfold F2Sat.satStr
  cases h : F2Sat.decodeForm phi with
  | none => simp [h]
  | some p =>
      simp [h]
      exact satAt_swap_id m m' hm hm' p

theorem id_uniqueNames_zero (phi : Formula) (m : Nat)
    (hu : F2Nam.UniqueNames
      (F2Sat.satStr F3Monotonicity.natModel id) phi m) : m = 0 := by
  by_cases hm0 : m = 0
  · exact hm0
  have hnext : F2Sat.satStr F3Monotonicity.natModel id phi (m + 1) :=
    (satStr_swap_id phi m (m + 1) hm0 (by omega)).1 hu.1
  have heq := hu.2 (m + 1) hnext
  omega

-- (2) Concrete AdequateStep at the FIRST real hierarchy layer.
theorem id_namList_all_zero (n : Nat) :
    ∀ x ∈ F2Nam.namList (F2Sat.satStr F3Monotonicity.natModel id) n,
      x = 0 := by
  intro x hx
  rcases (F2Nam.namList_exact _ n x).1 hx with ⟨phi, hlen, hu⟩
  exact id_uniqueNames_zero phi x hu

theorem id_listMax_zero (n : Nat) :
    F2Nam.listMax
      (F2Nam.namList (F2Sat.satStr F3Monotonicity.natModel id) n) = 0 :=
  F4AdequateInstance.listMax_eq_zero_of_all_eq_zero _ (id_namList_all_zero n)

def id_interp : F3Interpretation.Interpretation
    (F2Sat.satStr F3Monotonicity.natModel id)
    (F2Sat.satStr F3Monotonicity.natModel
      (F3Hierarchy.RRf F3Monotonicity.natModel id)) 6 where
  tr := fun _ => eqZeroPhi
  preserves := by
    intro phi m hu
    have hm : m = 0 := id_uniqueNames_zero phi m hu
    subst m
    exact eqZeroPhi_unique _
  bound := by
    intro phi
    rw [eqZeroPhi_size]
    omega

theorem id_gain (n : Nat) :
    F3Interpretation.DiagonalGainVia
      (F2Sat.satStr F3Monotonicity.natModel id)
      (F2Sat.satStr F3Monotonicity.natModel
        (F3Hierarchy.RRf F3Monotonicity.natModel id)) n 6 := by
  refine ⟨F4ConcreteStep.gOraclePhi, 1, ?_, ?_, ?_⟩
  · rw [F4ConcreteStep.gOraclePhi_size]
    omega
  · exact F4ConcreteStep.natModel_step_g_unique id
  · rw [id_listMax_zero]
    omega

-- AdequateStep at Rk M 0 (Rk_zero says this is id).
def r0_adequate : F3Adequate.AdequateStep F3Monotonicity.natModel
    (F3Hierarchy.Rk F3Monotonicity.natModel 0) 6 := by
  rw [F3Hierarchy.Rk_zero]
  exact { interp := id_interp, gain := id_gain }

theorem r0_G1Closed :
    F3Interpretation.G1Closed F3Monotonicity.natModel
      (F3Hierarchy.Rk F3Monotonicity.natModel 0) 6 :=
  F3Adequate.interp_of_adequate F3Monotonicity.natModel
    (F3Hierarchy.Rk F3Monotonicity.natModel 0) 6 r0_adequate

theorem id_step_strict (n : Nat) :
    F2Nam.RR (F2Sat.satStr F3Monotonicity.natModel id) n <
      F2Nam.RR (F2Sat.satStr F3Monotonicity.natModel
        (F3Hierarchy.RRf F3Monotonicity.natModel id)) (n + 6) :=
  F3Adequate.step_strict_of_adequate F3Monotonicity.natModel id 6 n
    (by simpa [F3Hierarchy.Rk_zero] using r0_adequate)

-- (3) INSTANTIATING chain_strict at k = 0: the Rayo -> R_2 step.
theorem chain_first_strict (n : Nat) :
    F2Nam.RR (F2Sat.satStr F3Monotonicity.natModel
      (F3Hierarchy.Rk F3Monotonicity.natModel 0)) n <
      F2Nam.RR (F2Sat.satStr F3Monotonicity.natModel
        (F3Hierarchy.Rk F3Monotonicity.natModel 1)) (n + 6) := by
  have h := F3Adequate.chain_strict F3Monotonicity.natModel 6 0
    (by
      intro j hj
      have hj0 : j = 0 := by omega
      subst j
      exact r0_adequate) n
  simpa using h

end F4ChainFirst
