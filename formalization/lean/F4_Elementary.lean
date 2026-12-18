/- F4_Elementary.lean -- Stage F4 (universe tower, elementary propagation)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 ("U(0) subset ... subset U(10)",
   "U(i) satisfies the previous layer's theory", "Lambda_4 finite transitive
   model tower") and section 5 (finite truncations); serves STATUS.md #10,
   #13, and the tower-side reading of #6/#7/#8.

   WHAT IS NEW HERE (machine-checked, no axioms, no holes):
   Previously F4_Tower.lean left "U(i) satisfies the previous layer's
   theory" as FOUR isolated Prop fields, and F4_Garden.lean connected only
   the tower TOP to the F2 semantic chain. This file turns those clauses
   into a CHECKABLE PROPAGATION CHAIN:
     - LayerBundle: a parameterised F2Sat.Model on EVERY one of the 11
       levels, not just the top.
     - Elementary: the one-step elementary-embedding clause as an explicit
       parameter (a field of the argument, NOT an axiom).
     - elementary_chain: the 10-step propagation theorem, so satisfaction
       at U(0) is equivalent to satisfaction at U(10) along the composite
       embedding. This is a real induction, not a restated assumption.
     - TheoryAlong / theoryAlong_of_base: a finite theory front segment
       propagates from the bottom to the top.
     - towerRRChain: the 11 RR values (one per level), finite and enumerable;
       towerRR_chain_nondecreasing is CONDITIONAL on TowerExpansion.
     - towerSpecOfBundle: the four "signature blanks" of F4_Tower.TowerSpec
       are collected into ONE interface and assembled into a TowerSpec.
       This proves the interface CAN BE ASSEMBLED, not that it is inhabited.

   HONESTY BOUNDARY (unchanged, please read with F4_Tower/F4_Garden):
   LayerBundle's mem/eq/natEmb, Elementary's preservation clause,
   TowerExpansion's naming-expansion step, and UniverseAxiomBundle's
   set-theoretic clauses are ALL explicit PARAMETERS. Bare Lean 4.20 here
   has no mathlib / no set-theory library, so the real ZFC + Grothendieck
   universe axiom model of V is NOT constructed, and UniverseAxiomBundle
   is NOT shown inhabited. STATUS.md #10 stays P (paper argument), #13
   stays U / Open, #6/#7/#8 stay A; the 15 assertion grades are unchanged.
   `gardenOfBundle` is a DEGENERATE garden (definable / gardenClause = False)
   used only to show the tower-top fields fit the existing GardenSpec
   interface; it is NOT the Lambda_5 mini-garden.
   NO axioms, NO large cardinals introduced. -/

import F1_EnumExact
import F2_RR
import F3_Monotonicity
import F4_Tower
import F4_Garden
import F3_Hierarchy

namespace F4Elementary

open F2Nam
open F4Tower

-- (1) A parameterised model on EVERY level, not only U(10).
structure LayerBundle (T : F4Tower.TowerSpec) where
  memAt : ∀ i, T.U i → T.U i → Prop
  eqAt : ∀ i, T.U i → T.U i → Prop
  natEmbAt : ∀ i, Nat → T.U i

def layerModel {T : F4Tower.TowerSpec} (B : LayerBundle T) (i : Nat) :
    F2Sat.Model where
  D := T.U i
  mem := B.memAt i
  eq := B.eqAt i
  natEmb := B.natEmbAt i

-- Assignment pushed forward along the composite embedding, by structural
-- recursion on the finite height (no transfinite rule).
def embedAssign (T : F4Tower.TowerSpec) :
    ∀ k, (Nat → T.U 0) → (Nat → T.U k)
  | 0, s => s
  | Nat.succ k, s => fun j => T.embed k (embedAssign T k s j)

theorem embedAssign_zero (T : F4Tower.TowerSpec) (s : Nat → T.U 0) :
    embedAssign T 0 s = s := rfl

theorem embedAssign_succ (T : F4Tower.TowerSpec) (k : Nat)
    (s : Nat → T.U 0) :
    embedAssign T (k + 1) s =
      fun j => T.embed k (embedAssign T k s j) := rfl

-- (2) The one-step elementary clause as an EXPLICIT PARAMETER.
-- It says the embedding U(i) -> U(i+1) preserves and reflects satisfaction
-- of every formula of the oracle micro-language.
def Elementary {T : F4Tower.TowerSpec} (B : LayerBundle T) : Prop :=
  ∀ i (_hi : i < F4Tower.towerHeight) (f : Nat → Nat) (p : F2Sat.Form),
    ∀ s : F2Sat.assign (layerModel B i),
      F2Sat.sat (layerModel B i) f p s ↔
      F2Sat.sat (layerModel B (i + 1)) f p
        (fun j => T.embed i (s j))

theorem elementary_refl_shape {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (hE : Elementary B) : Elementary B := hE

-- (3) THE propagation theorem: satisfaction travels from U(0) to U(k)
-- along the composite embedding, for every k <= 10. Real induction over
-- the 10 finite steps; no ordinal-indexed layer, no limit rule.
theorem elementary_chain {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (hE : Elementary B) (f : Nat → Nat) (p : F2Sat.Form)
    (s0 : Nat → T.U 0) :
    ∀ k, k ≤ F4Tower.towerHeight →
      (F2Sat.sat (layerModel B 0) f p s0 ↔
       F2Sat.sat (layerModel B k) f p (embedAssign T k s0)) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp [embedAssign]
  | succ k ih =>
      intro hk
      have hk_le : k ≤ F4Tower.towerHeight := by omega
      have hk_lt : k < F4Tower.towerHeight := by omega
      have hprev := ih hk_le
      have hstep := hE k hk_lt f p (embedAssign T k s0)
      rw [embedAssign_succ]
      exact Iff.trans hprev hstep

theorem elementary_top {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (hE : Elementary B) (f : Nat → Nat) (p : F2Sat.Form)
    (s0 : Nat → T.U 0) :
    F2Sat.sat (layerModel B 0) f p s0 ↔
    F2Sat.sat (layerModel B F4Tower.towerHeight) f p
      (embedAssign T F4Tower.towerHeight s0) :=
  elementary_chain B hE f p s0 F4Tower.towerHeight (by omega)

-- (4) A FINITE theory front segment propagates from bottom to top.
def TheoryAlong {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (f : Nat → Nat) (s0 : Nat → T.U 0) (th : List F2Sat.Form) : Prop :=
  ∀ k, k ≤ F4Tower.towerHeight →
    ∀ p ∈ th, F2Sat.sat (layerModel B k) f p (embedAssign T k s0)

theorem theoryAlong_of_base {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (hE : Elementary B) (f : Nat → Nat) (s0 : Nat → T.U 0)
    (th : List F2Sat.Form)
    (h0 : ∀ p ∈ th, F2Sat.sat (layerModel B 0) f p s0) :
    TheoryAlong B f s0 th := by
  intro k hk p hp
  exact (elementary_chain B hE f p s0 k hk).1 (h0 p hp)

theorem theoryAlong_top {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (hE : Elementary B) (f : Nat → Nat) (s0 : Nat → T.U 0)
    (th : List F2Sat.Form)
    (h0 : ∀ p ∈ th, F2Sat.sat (layerModel B 0) f p s0) :
    ∀ p ∈ th, F2Sat.sat (layerModel B F4Tower.towerHeight) f p
      (embedAssign T F4Tower.towerHeight s0) :=
  theoryAlong_of_base B hE f s0 th h0 F4Tower.towerHeight (by omega)

-- (5) The tower never collapses: distinct U(0) elements stay distinct at
-- every one of the 11 levels (from F4_Tower's injectivity proof).
theorem tower_levels_distinct (T : F4Tower.TowerSpec)
    (x y : T.U 0) (hxy : x ≠ y) :
    ∀ k, F4Tower.embedChain T k x ≠ F4Tower.embedChain T k y := by
  intro k h
  exact hxy (F4Tower.embed_chain_injective T k x y h)

-- (6) Tower top fits the EXISTING GardenSpec interface (degenerate garden).
-- This shows the four top-level fields can be fed into F4_Garden.topModel;
-- definable/gardenClause are False, so this is NOT the real Lambda_5 garden.
def gardenOfBundle {T : F4Tower.TowerSpec} (B : LayerBundle T) :
    F4Garden.GardenSpec T where
  topMem := B.memAt F4Tower.towerHeight
  topEq := B.eqAt F4Tower.towerHeight
  topNatEmb := B.natEmbAt F4Tower.towerHeight
  definable := fun _ _ _ => False
  definable_unique := by
    intro i c m m' h
    contradiction
  cnf := fun _ => 0
  cnf_in_tower := by
    intro i
    simp [F4Tower.towerHeight]
  gardenClause := fun _ _ _ => False

theorem topModel_eq_layerModel {T : F4Tower.TowerSpec} (B : LayerBundle T) :
    F4Garden.topModel (gardenOfBundle B) =
      layerModel B F4Tower.towerHeight := by
  rfl

theorem towerTopRR_eq {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (f : Nat → Nat) (n : Nat) :
    F4Garden.towerTopRR (gardenOfBundle B) f n =
      F2RR.rr (layerModel B F4Tower.towerHeight) f n := by
  rfl

-- (7) One RR value per level: a FINITE, enumerable 11-element chain.
noncomputable def towerRRChain {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (f : Nat → Nat) (n : Nat) : List Nat :=
  F4Tower.towerIndices.map fun i => F2RR.rr (layerModel B i) f n

theorem towerRRChain_length {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (f : Nat → Nat) (n : Nat) :
    (towerRRChain B f n).length = F4Tower.towerHeight + 1 := by
  simp [towerRRChain, F4Tower.towerIndices, F4Tower.towerHeight]

theorem mem_towerRRChain {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (f : Nat → Nat) (n : Nat) (m : Nat) :
    m ∈ towerRRChain B f n ↔
      ∃ i, i ≤ F4Tower.towerHeight ∧ m = F2RR.rr (layerModel B i) f n := by
  unfold towerRRChain
  simp only [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (F4Tower.tower_indices_finite (T) i).1 hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (F4Tower.tower_indices_finite (T) i).2 hi, rfl⟩

-- (8) CONDITIONAL non-decrease of the RR chain. TowerExpansion is an
-- explicit parameter (the tower-side counterpart of F3Monotonicity's
-- NamingExpansion / F3Adequate's AdequateStep). STRICTNESS IS NOT PROVED:
-- that would need G2 / the Rayo diagonalisation lemma, so #6/#7/#8 stay A.
structure TowerExpansion {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (f : Nat → Nat) where
  step : ∀ i (_hi : i < F4Tower.towerHeight),
    F3Monotonicity.NamingExpansion
      (F2Sat.satStr (layerModel B i) f)
      (F2Sat.satStr (layerModel B (i + 1)) f)

theorem towerRR_nondecreasing {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (f : Nat → Nat) (n : Nat) (H : TowerExpansion B f) :
    ∀ i (_hi : i < F4Tower.towerHeight),
      F2RR.rr (layerModel B i) f n ≤
        F2RR.rr (layerModel B (i + 1)) f n := by
  intro i hi
  exact F3Monotonicity.RR_mono
    (F2Sat.satStr (layerModel B i) f)
    (F2Sat.satStr (layerModel B (i + 1)) f) n (H.step i hi)

theorem towerRR_chain_nondecreasing {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (f : Nat → Nat) (n : Nat) (H : TowerExpansion B f) :
    F2RR.rr (layerModel B 0) f n ≤
      F2RR.rr (layerModel B F4Tower.towerHeight) f n := by
  have hstep := towerRR_nondecreasing B f n H
  have h : ∀ k, k ≤ F4Tower.towerHeight →
      F2RR.rr (layerModel B 0) f n ≤ F2RR.rr (layerModel B k) f n := by
    intro k
    induction k with
    | zero => intro _; exact Nat.le_refl _
    | succ k ih =>
        intro hk
        have hk_le : k ≤ F4Tower.towerHeight := by omega
        have hk_lt : k < F4Tower.towerHeight := by omega
        exact Nat.le_trans (ih hk_le) (hstep k hk_lt)
  exact h F4Tower.towerHeight (by omega)

-- (9) The four "signature blanks" of F4_Tower.TowerSpec collected into ONE
-- interface, then ASSEMBLED into a TowerSpec. This proves the interface
-- can be assembled; it does NOT prove the interface is inhabited, and it
-- does NOT construct V or invoke the Grothendieck universe axiom.
structure UniverseAxiomBundle where
  U : Nat → Type
  embed : ∀ i, U i → U (i + 1)
  embed_inj : ∀ i x y, embed i x = embed i y → x = y
  satisfiesPrev : ∀ i, i < F4Tower.towerHeight → Prop
  rankIndex : Nat → Nat
  universeClause : ∀ i, i < F4Tower.towerHeight → Prop
  memAgrees : ∀ i, i < F4Tower.towerHeight → Prop
  prevModelClause : ∀ i, i < F4Tower.towerHeight → Prop

def towerSpecOfBundle (B : UniverseAxiomBundle) : F4Tower.TowerSpec where
  U := B.U
  embed := B.embed
  embed_inj := B.embed_inj
  satisfiesPrev := B.satisfiesPrev
  rankIndex := B.rankIndex
  universeClause := B.universeClause
  memAgrees := B.memAgrees
  prevModelClause := B.prevModelClause

theorem towerSpecOfBundle_fields (B : UniverseAxiomBundle) :
    (towerSpecOfBundle B).U = B.U ∧
    (∀ i, (towerSpecOfBundle B).U i = B.U i) ∧
    (towerSpecOfBundle B).rankIndex = B.rankIndex := by
  simp [towerSpecOfBundle]

-- The assembled tower still has exactly 11 levels and no limit rule:
-- the finite combinatorial theorems of F4_Tower apply to it unchanged.
theorem assembled_tower_finite (B : UniverseAxiomBundle) :
    ∀ i, i ∈ F4Tower.towerIndices ↔ i ≤ F4Tower.towerHeight :=
  F4Tower.tower_indices_finite (towerSpecOfBundle B)

-- (10) F3's finite 10-step hierarchy can be run at ANY level's model.
-- This connects the F3 recursion to the tower without claiming any value
-- inequality between levels (that would be the A-grade gap).
noncomputable def towerRk {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (i : Nat) : Nat → (Nat → Nat) :=
  F3Hierarchy.Rk (layerModel B i)

theorem towerRk_is_fun {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (i : Nat) (k : Nat) : ∃ g : Nat → Nat, g = towerRk B i k :=
  F3Hierarchy.Rk_is_fun (layerModel B i) k

theorem towerRk_expanded {T : F4Tower.TowerSpec} (B : LayerBundle T)
    (i : Nat) :
    towerRk B i 10 = F3Hierarchy.Rk (layerModel B i) 10 := rfl

end F4Elementary
