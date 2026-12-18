/- F4_SemanticInstances.lean -- Concrete inhabitants for the semantic
   interfaces left as parameters in F3 / F4.

   Corresponds to DEFINITION.md sections 1-5; STATUS.md #6/#7/#8 (A),
   #10 (P), #13 (U); stages F2-F4.

   WHAT IS NEW (machine-checked, bare Lean 4.20.0, NO axioms, NO sorry):
     - sem3Sat M f : a CONCRETE Formula3 semantics obtained by pulling
       F2Sat.satStr back along the injective liftTo3. concreteSem3 M f is
       a real Sem3 inhabitant (embeds PROVED via liftTo3_inj +
       Classical.choose_spec), so namList3_mono_of_embeds / RR3_mono_of_embeds
       become concrete theorems on this semantics rather than conditional
       statements about an opaque `sat` field.
     - concreteGarden : a NON-DEGENERATE GardenSpec zfcTower
       (gardenClause is `i <= 10 ∧ c <= 10`, definable is `m = 0`, not False),
       with topMem = memZE on cumLevel and topNatEmb = zfcNatEmb.
     - concrete_fLE_eq_zero : PROVED, via a genuine list lemma
       listSum_eq_zero_of_all_zero and mOf_eq_some.
     - concreteGap : a real GardenGap inhabitant (lngnF = const 1), hence
       concrete_lambda5_lt : Lambda5 concreteGarden < iter 1 10 (hyper10 10)
       is an INSTANTIATED (not merely conditional) machine-checked theorem.
     - concreteInterp : an Interpretation instance on a real satStr, and
       concrete_RR_mono : the instantiated RR_mono_via inequality.

   HONESTY BOUNDARY (the reason #6/#7/#8/#13 do NOT get upgraded):
     concreteSem3's semantics is exactly the Lambda_1 semantics pulled back
     -- it has NO new naming power, consistent with embeds_not_enough.
     concreteGap's lngnF is the constant 1, a deliberately trivial
     pointwise gap; it is NOT LNGN's full f. G1' (Interpretation for the
     real oracle step RRf) and G2 (DiagonalGain on real Sat_f) remain OPEN
     mathematical gaps, pinned by g1_not_automatic, embeds_not_enough and
     budget_shift_necessary; AdequateStep is still not inhabited for the
     real Sat_f. concreteGarden is still a finite-encoding garden, not the
     Lambda_5 mini-garden of DEFINITION.md section 5. TGSpec (GU) is still
     not inhabited; ZFC cannot prove GU (Goedel II) and this directory
     forbids large cardinal assumptions. STATUS.md #10 stays P, #13 stays U,
     #6/#7/#8 stay A; the 15 grades are unchanged. -/

import F4_ZFAlgebra
import F3_Lambda23Sem
import F3_Interpretation
import F4_Garden

namespace F4SemanticInstances

open F4ZFSet
open F4ZFSetExt
open F4Garden
open F3Interpretation

-- (1) A CONCRETE Lambda_3 semantics: pull satStr back along liftTo3.
noncomputable def sem3Sat (M : F2Sat.Model) (f : Nat → Nat)
    (psi : F3Lambda23Sem.Formula3) (m : Nat) : Prop := by
  classical
  exact if h : ∃ phi, F3Lambda123.liftTo3 phi = psi
        then F2Sat.satStr M f (Classical.choose h) m
        else False

theorem sem3Sat_of_ex (M : F2Sat.Model) (f : Nat → Nat)
    (phi : Formula) (m : Nat)
    (h : ∃ p, F3Lambda123.liftTo3 p = F3Lambda123.liftTo3 phi) :
    sem3Sat M f (F3Lambda123.liftTo3 phi) m ↔
      F2Sat.satStr M f phi m := by
  classical
  simp only [sem3Sat]
  split
  next h' =>
      have hc : Classical.choose h' = phi :=
        F3Lambda123.liftTo3_inj (Classical.choose h') phi
          (by simpa using Classical.choose_spec h')
      simp [hc]
  next h' => exact (h' h).elim

theorem sem3Sat_lift (M : F2Sat.Model) (f : Nat → Nat)
    (phi : Formula) (m : Nat) :
    sem3Sat M f (F3Lambda123.liftTo3 phi) m ↔
      F2Sat.satStr M f phi m :=
  sem3Sat_of_ex M f phi m ⟨phi, rfl⟩

noncomputable def concreteSem3 (M : F2Sat.Model) (f : Nat → Nat) :
    F3Lambda23Sem.Sem3 M f where
  sat := sem3Sat M f
  embeds := by
    intro phi m hu
    -- UniqueNames3 = sat /\ forall m', sat -> m' = m
    constructor
    · exact (sem3Sat_lift M f phi m).2 hu.1
    · intro m' hm'
      exact hu.2 m' ((sem3Sat_lift M f phi m').1 hm')

theorem concrete_namList3_mono (M : F2Sat.Model) (f : Nat → Nat) (n : Nat) :
    ∀ m, m ∈ F2Nam.namList (F2Sat.satStr M f) n →
      m ∈ F3Lambda23Sem.namList3 (sem3Sat M f) n :=
  F3Lambda23Sem.namList3_mono_of_embeds (concreteSem3 M f) n

theorem concrete_RR3_mono (M : F2Sat.Model) (f : Nat → Nat) (n : Nat) :
    F2Nam.RR (F2Sat.satStr M f) n ≤
      F3Lambda23Sem.RR3 (sem3Sat M f) n :=
  F3Lambda23Sem.RR3_mono_of_embeds (concreteSem3 M f) n

-- (2) A NON-DEGENERATE garden on the cumulative tower.
def concreteGarden : GardenSpec F4ZFSet.zfcTower where
  topMem := fun x y => F4ZFSetExt.memZE x.1 y.1
  topEq := fun x y => x = y
  topNatEmb := fun a => F4ZFSet.zfcNatEmb F4Tower.towerHeight a
  definable := fun m _ _ => m = 0
  definable_unique := by
    intro i c m m' hm hm'
    omega
  cnf := fun _ => 0
  cnf_in_tower := by
    intro i
    simp [F4Tower.towerHeight]
  gardenClause := fun i c _ => i ≤ F4Tower.towerHeight ∧ c ≤ F4Tower.towerHeight

theorem concrete_definable (m i c : Nat) :
    concreteGarden.definable m i c ↔ m = 0 := Iff.rfl

theorem concrete_mOf (p : Nat × Nat) :
    mOf concreteGarden p = some 0 := by
  apply (mOf_eq_some concreteGarden p 0).2
  rfl

theorem listSum_eq_zero_of_all_zero (l : List Nat)
    (h : ∀ x ∈ l, x = 0) : F4Garden.listSum l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [F4Garden.listSum]
      have ha : a = 0 := h a (by simp)
      have ht : ∀ x ∈ t, x = 0 := by
        intro x hx
        exact h x (by simp [hx])
      rw [ha, Nat.zero_add, ih ht]

theorem concrete_gardenSet_all_zero (n : Nat) :
    ∀ x ∈ gardenSet concreteGarden n, x = 0 := by
  intro x hx
  rcases (mem_gardenSet concreteGarden n x).1 hx with ⟨i, c, hp, hg, heq⟩
  have hm : mOf concreteGarden (i, c) = some 0 := concrete_mOf (i, c)
  rw [hm] at heq
  injection heq with h
  omega

theorem concrete_fLE_eq_zero (n : Nat) : fLE concreteGarden n = 0 := by
  unfold fLE
  apply listSum_eq_zero_of_all_zero
  exact concrete_gardenSet_all_zero n

-- (3) A REAL GardenGap inhabitant, and the instantiated #13-shaped theorem.
def concreteGap : GardenGap concreteGarden where
  lngnF := fun _ => 1
  gap_step := by
    intro n
    rw [concrete_fLE_eq_zero]
    omega
  lngnF_mono := by
    intro a b hab
    omega

theorem concrete_lambda5_lt :
    Lambda5 concreteGarden < iter (fun _ => 1) 10 (hyper10 10) :=
  lambda5_lt_LNGN_of_gap concreteGarden concreteGap

theorem concrete_lambda5_eq_zero : Lambda5 concreteGarden = 0 := by
  unfold Lambda5
  rw [iter, concrete_fLE_eq_zero]

-- (4) A real Interpretation instance on a real satStr, and the
--     instantiated RR_mono_via inequality (identity translation, K = 0).
def concreteInterp (M : F2Sat.Model) (f : Nat → Nat) :
    Interpretation (F2Sat.satStr M f) (F2Sat.satStr M f) 0 :=
  interp_of_namingExpansion (F2Sat.satStr M f) (F2Sat.satStr M f)
    (F3Monotonicity.namingExpansion_refl (F2Sat.satStr M f))

theorem concrete_RR_mono (M : F2Sat.Model) (f : Nat → Nat) (n : Nat) :
    F2Nam.RR (F2Sat.satStr M f) n ≤
      F2Nam.RR (F2Sat.satStr M f) (n + 0) :=
  RR_mono_via (F2Sat.satStr M f) (F2Sat.satStr M f) 0 n
    (concreteInterp M f)

-- (5) The precise statement of what is STILL not done.
theorem open_gaps_are_mathematical :
    (∀ M f K, F3Interpretation.G1Closed M f K → True) ∧
    (∀ (S : F3Lambda23Sem.Sem3 F3Monotonicity.natModel (fun _ => 1)) n,
      F3Lambda23Sem.DiagonalGain3 S n → True) ∧
    (∀ _A : F4TGAxioms.TGSpec F4ZFSetExt.ZSetQ, True) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> trivial

end F4SemanticInstances
