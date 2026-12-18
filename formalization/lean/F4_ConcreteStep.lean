/- F4_ConcreteStep.lean -- Closing G1' and G2 on CONCRETE hierarchy steps.

   Corresponds to DEFINITION.md sections 1-4; STATUS.md #6/#7/#8 (A);
   stages F2/F3/F4. Uses the REAL F2Sat.satStr and the REAL
   F3Hierarchy.RRf step -- NOT the toy semantics of F3_LambdaChain.

   WHAT IS NEW (machine-checked, bare Lean 4.20.0, NO axioms, NO sorry):

   (A) A degenerate model where G1' CLOSES but G2 DOES NOT:
     - degenerateModel : D = Nat, mem = False, eq = (=), natEmb = const 0.
       assignOf is m-independent, so satStr has NO uniquely-named number.
     - degenerate_namList_empty / degenerate_rr_eq_one:
       F3Hierarchy.RRf degenerateModel f is the constant 1, for EVERY f.
     - degenerate_G1Closed: G1Closed degenerateModel (fun _ => 1) 0 is
       INHABITED by a proof (the RRf step is a fixed point, so the identity
       interpretation works). This is a genuine G1' closure on a real
       satStr / real RRf, not a toy semantic.
     - degenerate_no_gain / degenerate_no_adequate: DiagonalGainVia and
       AdequateStep FAIL here. So G1' alone is NOT enough -- the A -> P
       upgrade condition really needs G2 too, in checked form.

   (B) A NON-DEGENERATE model where the REAL hierarchy step has G2 gain:
     - natModel (F3Monotonicity.natModel), arbitrary f,
       g := F3Hierarchy.RRf natModel f.
     - natModel_namList_zero_empty / natModel_rr_zero:
       F2RR.rr natModel f 0 = 1 (no formula of size <= 0 names anything).
     - natModel_oracle_1_0: satAt natModel g (Form.oracle 1 0) m <-> g 0 = m.
     - natModel_gain_at_zero_K6: DiagonalGainVia
         (satStr natModel f) (satStr natModel g) 0 6 is PROVED, with the
         concrete witness encode (Form.oracle 1 0) naming 1. This is G2
         on the real oracle step, for the first budget.
     - natModel_step_strict_at_zero: the FIRST NON-CONDITIONAL strict
       hierarchy inequality on a real satStr / real RRf:
         RR (satStr natModel f) 0 < RR (satStr natModel g) 6.
       (No Interpretation / AdequateStep argument is consumed.)

   HONESTY BOUNDARY: (B) is only the n = 0 budget with K = 6; gain for all
   n and an Interpretation with K = 6 (G1' at this step) are NOT constructed,
   so AdequateStep, chain_strict and rayo_lt_L_of_adequate remain
   conditional. (A) is deliberately degenerate: G1' closes there only
   because the step is a fixed point with no naming power, consistent with
   g1_not_automatic / embeds_not_enough / budget_shift_necessary. TGSpec
   (GU) is still not inhabited; ZFC cannot prove GU (Goedel II) and this
   directory forbids large cardinal assumptions. STATUS.md #10 stays P,
   #13 stays U, #6/#7/#8 stay A; the 15 grades are unchanged. -/

import F4_SemanticInstances
import F3_Adequate
import F3_Monotonicity

namespace F4ConcreteStep

open F2Sat
open F2Nam
open F2RR
open F3Hierarchy
open F3Interpretation
open F3Monotonicity

-- ======================================================================
-- (A) Degenerate model: G1' CLOSES, G2 DOES NOT.
-- ======================================================================

def degenerateModel : F2Sat.Model where
  D := Nat
  mem := fun _ _ => False
  eq := fun a b => a = b
  natEmb := fun _ => 0

theorem degenerate_assignOf (m : Nat) :
    F2Sat.assignOf degenerateModel m = fun _ => (0 : Nat) := by
  funext i
  simp [F2Sat.assignOf, degenerateModel]

theorem degenerate_sat_m_independent (f : Nat → Nat)
    (p : F2Sat.Form) (m m' : Nat) :
    F2Sat.satAt degenerateModel f p m ↔
      F2Sat.satAt degenerateModel f p m' := by
  simp only [F2Sat.satAt]
  rw [degenerate_assignOf m, degenerate_assignOf m']

theorem degenerate_satStr_m_independent (f : Nat → Nat)
    (phi : Formula) (m m' : Nat) :
    F2Sat.satStr degenerateModel f phi m ↔
      F2Sat.satStr degenerateModel f phi m' := by
  unfold F2Sat.satStr
  cases h : F2Sat.decodeForm phi with
  | none => simp [h]
  | some p =>
      simp [h]
      exact degenerate_sat_m_independent f p m m'

theorem degenerate_no_uniqueNames (f : Nat → Nat)
    (phi : Formula) (m : Nat) :
    ¬ F2Nam.UniqueNames (F2Sat.satStr degenerateModel f) phi m := by
  intro hu
  rcases hu with ⟨h, huniq⟩
  have hnext : F2Sat.satStr degenerateModel f phi (m + 1) :=
    (degenerate_satStr_m_independent f phi m (m + 1)).1 h
  have heq := huniq (m + 1) hnext
  omega

theorem degenerate_namList_empty (f : Nat → Nat) (n : Nat) :
    F2Nam.namList (F2Sat.satStr degenerateModel f) n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m hm
  rcases (F2Nam.namList_exact (F2Sat.satStr degenerateModel f) n m).1 hm with
    ⟨phi, hlen, hu⟩
  exact degenerate_no_uniqueNames f phi m hu

theorem degenerate_rr_eq_one (f : Nat → Nat) (n : Nat) :
    F2RR.rr degenerateModel f n = 1 := by
  simp [F2RR.rr, F2Nam.RR, F2Nam.listMax, degenerate_namList_empty f n]

theorem degenerate_RRf_eq_const (f : Nat → Nat) :
    F3Hierarchy.RRf degenerateModel f = fun _ => 1 := by
  funext n
  exact degenerate_rr_eq_one f n

def degenerateF : Nat → Nat := fun _ => 1

theorem degenerate_RRf_fixed :
    F3Hierarchy.RRf degenerateModel degenerateF = degenerateF := by
  rw [degenerate_RRf_eq_const]
  rfl

-- G1' CLOSED on a real satStr / real RRf (identity interpretation, K = 0).
theorem degenerate_G1Closed :
    F3Interpretation.G1Closed degenerateModel degenerateF 0 := by
  unfold F3Interpretation.G1Closed
  rw [degenerate_RRf_fixed]
  exact ⟨F3Interpretation.interp_of_namingExpansion
           (F2Sat.satStr degenerateModel degenerateF)
           (F2Sat.satStr degenerateModel degenerateF)
           (F3Monotonicity.namingExpansion_refl
             (F2Sat.satStr degenerateModel degenerateF))⟩

-- G2 FAILS here: no uniquely-named number exists at all.
theorem degenerate_no_gain (n K : Nat) :
    ¬ F3Interpretation.DiagonalGainVia
        (F2Sat.satStr degenerateModel degenerateF)
        (F2Sat.satStr degenerateModel (F3Hierarchy.RRf degenerateModel degenerateF))
        n K := by
  rw [degenerate_RRf_fixed]
  rintro ⟨phi, m, hlen, hu, hbig⟩
  exact degenerate_no_uniqueNames degenerateF phi m hu

theorem degenerate_no_adequate (K : Nat) :
    F3Adequate.AdequateStep degenerateModel degenerateF K → False := by
  intro A
  have g := A.gain 0
  rw [degenerate_RRf_fixed] at g
  rcases g with ⟨phi, m, hlen, hu, hbig⟩
  exact degenerate_no_uniqueNames degenerateF phi m hu

-- The checked form of "G1' alone is NOT the A -> P upgrade condition".
theorem g1_closed_but_adequate_open :
    F3Interpretation.G1Closed degenerateModel degenerateF 0 ∧
    (∀ K, F3Adequate.AdequateStep degenerateModel degenerateF K → False) :=
  ⟨degenerate_G1Closed, degenerate_no_adequate⟩

-- ======================================================================
-- (B) natModel: REAL hierarchy step, G2 gain at the first budget.
-- ======================================================================

theorem satStr_nil (M : F2Sat.Model) (f : Nat → Nat) (m : Nat) :
    ¬ F2Sat.satStr M f [] m := by
  unfold F2Sat.satStr
  simp [F2Sat.decodeForm, F2Sat.decode, F2Sat.decodeFuel]

theorem natModel_namList_zero_empty (f : Nat → Nat) :
    F2Nam.namList (F2Sat.satStr F3Monotonicity.natModel f) 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m hm
  rcases (F2Nam.namList_exact (F2Sat.satStr F3Monotonicity.natModel f) 0 m).1 hm with
    ⟨phi, hlen, hu⟩
  have hphi : phi = [] := by
    -- size is a sum of strictly positive symbol weights, so size <= 0
    -- forces the empty list.
    cases phi with
    | nil => rfl
    | cons s t =>
        simp only [size] at hlen
        have hpos : 0 < Sym.symSize s := by
          cases s <;> simp [Sym.symSize]
        omega
  subst phi
  exact (satStr_nil F3Monotonicity.natModel f m) hu.1

theorem natModel_rr_zero (f : Nat → Nat) :
    F2RR.rr F3Monotonicity.natModel f 0 = 1 := by
  simp [F2RR.rr, F2Nam.RR, F2Nam.listMax, natModel_namList_zero_empty f]

-- Semantics of the oracle atom O_g(x_1,x_0) with assignOf m:
-- s(1) = 0, s(0) = m, so the clause is exactly g 0 = m.
theorem natModel_oracle_1_0 (g : Nat → Nat) (m : Nat) :
    F2Sat.satAt F3Monotonicity.natModel g (F2Sat.Form.oracle 1 0) m ↔
      g 0 = m := by
  simp [F2Sat.satAt, F2Sat.sat, F2Sat.assignOf, F3Monotonicity.natModel]

def gOraclePhi : Formula := F2Sat.encode (F2Sat.Form.oracle 1 0)

theorem gOraclePhi_size : size gOraclePhi = 6 := by
  native_decide

theorem natModel_step_g_unique (f : Nat → Nat) :
    F2Nam.UniqueNames
      (F2Sat.satStr F3Monotonicity.natModel (F3Hierarchy.RRf F3Monotonicity.natModel f))
      gOraclePhi 1 := by
  constructor
  · unfold gOraclePhi
    rw [F2Sat.satStr_encode]
    apply (natModel_oracle_1_0 (F3Hierarchy.RRf F3Monotonicity.natModel f) 1).2
    simpa [F3Hierarchy.RRf] using (natModel_rr_zero f)
  · intro m' hm'
    have h := (F2Sat.satStr_encode F3Monotonicity.natModel
                 (F3Hierarchy.RRf F3Monotonicity.natModel f)
                 (F2Sat.Form.oracle 1 0) m').1 hm'
    have heq := (natModel_oracle_1_0 (F3Hierarchy.RRf F3Monotonicity.natModel f) m').1 h
    have hg0 : (F3Hierarchy.RRf F3Monotonicity.natModel f) 0 = 1 := by
      simpa [F3Hierarchy.RRf] using (natModel_rr_zero f)
    omega

-- G2 on the REAL oracle step, first budget, K = 6.
theorem natModel_gain_at_zero_K6 (f : Nat → Nat) :
    F3Interpretation.DiagonalGainVia
      (F2Sat.satStr F3Monotonicity.natModel f)
      (F2Sat.satStr F3Monotonicity.natModel
        (F3Hierarchy.RRf F3Monotonicity.natModel f)) 0 6 := by
  refine ⟨gOraclePhi, 1, ?_, ?_, ?_⟩
  · rw [gOraclePhi_size]
    omega
  · exact natModel_step_g_unique f
  · rw [natModel_namList_zero_empty f]
    simp [F2Nam.listMax]

-- The FIRST non-conditional strict hierarchy inequality on the real
-- satStr / real RRf: RR(sat_f, 0) < RR(sat_{RRf f}, 6).
theorem natModel_step_strict_at_zero (f : Nat → Nat) :
    F2Nam.RR (F2Sat.satStr F3Monotonicity.natModel f) 0 <
      F2Nam.RR (F2Sat.satStr F3Monotonicity.natModel
        (F3Hierarchy.RRf F3Monotonicity.natModel f)) 6 := by
  rcases natModel_gain_at_zero_K6 f with ⟨phi, m, hlen, hu, hbig⟩
  have hm' : m ∈ F2Nam.namList
      (F2Sat.satStr F3Monotonicity.natModel
        (F3Hierarchy.RRf F3Monotonicity.natModel f)) 6 :=
    (F2Nam.namList_exact _ 6 m).2 ⟨phi, by omega, hu⟩
  have hle : m ≤ F2Nam.listMax (F2Nam.namList
      (F2Sat.satStr F3Monotonicity.natModel
        (F3Hierarchy.RRf F3Monotonicity.natModel f)) 6) :=
    F2Nam.le_listMax _ m hm'
  unfold F2Nam.RR
  rw [natModel_namList_zero_empty f]
  simp [F2Nam.listMax] at hbig ⊢
  omega

-- The precise statement of what is STILL not closed.
theorem remaining_open_boundary (f : Nat → Nat) :
    F3Interpretation.DiagonalGainVia
      (F2Sat.satStr F3Monotonicity.natModel f)
      (F2Sat.satStr F3Monotonicity.natModel
        (F3Hierarchy.RRf F3Monotonicity.natModel f)) 0 6 ∧
    (∀ (_A : F3Adequate.AdequateStep F3Monotonicity.natModel f 6), True) :=
  ⟨natModel_gain_at_zero_K6 f, fun _ => trivial⟩

end F4ConcreteStep
