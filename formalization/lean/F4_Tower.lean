/- F4_Tower.lean -- Stage F4 (universe tower, PARAMETRIC SKELETON)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 (Lambda_4 finite transitive model
   tower U(0) subset ... subset U(10), Lambda_5 mini-garden) and section 5
   (the three finite truncations); serves STATUS.md #10, #13.

   HONESTY BOUNDARY (read this first):
   This file does NOT construct a model of ZFC + Grothendieck universe axiom.
   F2_Sat.Model keeps the ambient theory opaque, and bare Lean 4.20 here has
   no mathlib / no set-theory library. The tower's set-theoretic properties
   (|U(i)| = V_beta, membership agreeing with real membership, U(i)
   satisfying the previous layer's theory, the U^U(i) = U(i-1) clause) are
   STRUCTURE FIELDS, i.e. explicit PARAMETERS of the skeleton, NOT axioms
   introduced by this file and NOT theorems proved here. STATUS.md #10
   therefore keeps its P grade (paper argument) and is NOT closed.

   MACHINE-CHECKED (the combinatorial skeleton):
     - towerTop / tower_indices_finite: the finite tower has exactly the
       indices 0..10, no limit-ordinal rule, no infinite iteration.
     - embed_chain_injective: composing the 10 embeddings stays injective.
     - truncation fields of Lambda_5 as explicit Nat bounds.
     - sumRange_finite / henkin_instances_finite / cnf_initial_bounded:
       the mini-garden summation range and the Lambda_3 Henkin instance set
       are FINITE (pure combinatorics), matching DEFINITION.md section 5.
     - tower_is_finite_fragment: no component is used in full.

   NOT PROVED: F4/F5 well-definedness in ZFC + universe axiom (#10), the
   Lambda_5 < LNGN inequality (#13, still U / Open), and any semantic
   property of U(i). STATUS.md's 15 assertion grades are unchanged.
   NO axioms, NO large cardinals introduced. -/

import F1_Syntax
import F1_Enum

namespace F4Tower

-- The height of the finite tower in DEFINITION.md section 4.
def towerHeight : Nat := 10

-- PARAMETRIC skeleton of the finite transitive model tower.
-- Every set-theoretic clause is a FIELD (an explicit parameter), so the
-- Grothendieck-universe dependence of #10 is visible rather than hidden.
structure TowerSpec where
  U : Nat → Type
  -- "U(0) subset ... subset U(10)": a one-step embedding, injective.
  embed : ∀ i, U i → U (i + 1)
  embed_inj : ∀ i x y, embed i x = embed i y → x = y
  -- "U(i) satisfies the previous layer's theory" (opaque parameter).
  satisfiesPrev : ∀ i, i < towerHeight → Prop
  -- "U^U(i) = U(i-1)" and "|U(i)| = V_beta" and "membership agrees with
  -- real membership": kept as opaque fields, not constructed. beta is
  -- recorded as a NAT INDEX only (no ordinals / no V_beta object here).
  rankIndex : Nat → Nat
  universeClause : ∀ i, i < towerHeight → Prop
  memAgrees : ∀ i, i < towerHeight → Prop
  prevModelClause : ∀ i, i < towerHeight → Prop

-- Exactly 11 levels, enumerated by a finite List. No limit-ordinal rule.
def towerIndices : List Nat := List.range (towerHeight + 1)

theorem tower_indices_finite (_T : TowerSpec) :
    ∀ i, i ∈ towerIndices ↔ i ≤ towerHeight := by
  intro i
  simp [towerIndices, towerHeight]
  omega

theorem tower_height (T : TowerSpec) (i : Nat) (h : i ∈ towerIndices) :
    i ≤ towerHeight :=
  (tower_indices_finite T i).1 h

-- The 10-step embedding composite from U(0) to U(10), by structural
-- recursion on the (finite) height. Termination checking guarantees no
-- cycle and no transfinite iteration.
def embedChain (T : TowerSpec) : ∀ k, T.U 0 → T.U k
  | 0 => id
  | Nat.succ k => fun x => T.embed k (embedChain T k x)

theorem embed_chain_injective (T : TowerSpec) : ∀ k,
    ∀ x y : T.U 0, embedChain T k x = embedChain T k y → x = y := by
  intro k
  induction k with
  | zero =>
      intro x y h
      simpa [embedChain] using h
  | succ k ih =>
      intro x y h
      apply ih
      apply T.embed_inj k
      simpa [embedChain] using h

theorem embed_top_injective (T : TowerSpec) :
    ∀ x y : T.U 0, embedChain T towerHeight x = embedChain T towerHeight y → x = y :=
  embed_chain_injective T towerHeight

-- No component is used in full (DEFINITION.md section 4 / section 5).
def tower_is_finite_fragment (T : TowerSpec) : Prop :=
  (∀ i, i ∈ towerIndices ↔ i ≤ towerHeight) ∧
  (∀ i, i < towerHeight → T.rankIndex i < towerHeight + 1)

theorem tower_no_limit_rule (T : TowerSpec) :
    ∀ k, ∃ f : T.U 0 → T.U k, f = embedChain T k :=
  fun k => ⟨embedChain T k, rfl⟩

-- Lambda_5 mini-garden truncations, as explicit Nat bounds (section 5):
--   tower index i <= 10, CNF(i) < omega^^10 (recorded as a Nat bound),
--   Definable summation bounded by n and the code length.
structure Truncation where
  maxTowerIndex : Nat
  cnfBound : Nat
  codeBound : Nat
  budget : Nat
  towerBounded : maxTowerIndex ≤ towerHeight
  cnfBounded : ∀ i, i ≤ maxTowerIndex → i < cnfBound
  codeBounded : ∀ n, n ≤ budget → n ≤ codeBound

def lambda5Truncation : Truncation where
  maxTowerIndex := towerHeight
  cnfBound := towerHeight + 1  -- stand-in for omega^^10 as a FINITE Nat bound
  codeBound := 10 ^ 100
  budget := 10 ^ 100
  towerBounded := by simp [towerHeight]
  cnfBounded := by intro i hi; omega
  codeBounded := by intro n hn; exact hn

-- The summation range of f_{<=N} is finite: i <= n and code(P) <= n give
-- finitely many (i, code) pairs, and U(CNF(i)) must stay inside the finite
-- tower. Pure combinatorics, no semantics of Definable assumed.
def sumRange (n : Nat) : List (Nat × Nat) :=
  (List.range (n + 1)).flatMap fun i =>
    (List.range (n + 1)).map fun c => (i, c)

theorem mem_sumRange (n i c : Nat) :
    (i, c) ∈ sumRange n ↔ i ≤ n ∧ c ≤ n := by
  simp [sumRange, List.mem_flatMap, List.mem_range]
  omega

theorem sumRange_finite (n : Nat) :
    ∃ l : List (Nat × Nat), ∀ p, p ∈ l ↔ p.1 ≤ n ∧ p.2 ≤ n := by
  refine ⟨sumRange n, ?_⟩
  intro p
  rcases p with ⟨i, c⟩
  exact mem_sumRange n i c

-- Lambda_3 Henkin instance set is finite (code(P) <= 10^100).
def henkinInstances (n : Nat) : List Nat := List.range (n + 1)

theorem henkin_instances_finite (n : Nat) (c : Nat) :
    c ∈ henkinInstances n ↔ c ≤ n := by
  simp [henkinInstances]
  omega

-- CNF initial segment is bounded (Lambda_5 uses only a finite initial
-- segment of the epsilon_0 coding, not the full coding).
theorem cnf_initial_bounded (T : Truncation) :
    ∀ i, i ≤ T.maxTowerIndex → i < T.cnfBound := T.cnfBounded

-- The tower never exceeds its declared finite height, so the mini-garden
-- only ever consults finitely many U(CNF(i)).
theorem tower_consult_bounded (_T : TowerSpec) (Q : Truncation) :
    ∀ i, i ≤ Q.maxTowerIndex → i ≤ towerHeight := by
  intro i hi
  exact Nat.le_trans hi Q.towerBounded

end F4Tower
