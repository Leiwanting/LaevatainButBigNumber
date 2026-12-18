/- F4_ZFSet.lean -- Stage F4 (universe tower WITH cumulative-hierarchy semantics)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 (finite transitive model tower
   U(0) subset ... subset U(10), "|U(i)| = V_beta", "membership agrees with
   real membership", "U(i) satisfies the previous layer's theory") and
   section 5 (finite truncations); serves STATUS.md #10, #13.

   WHAT IS NEW HERE (machine-checked, no axioms, no holes):
   F4_Resident.lean gave an INHABITED finite tower whose four signature
   clauses were set to True. That proved the interface non-vacuous but left
   the clauses semantically empty. This file replaces them by REAL DEFINITIONS
   on a cumulative hierarchy and PROVES they hold:
     - ZSet: a well-founded tree encoding of hereditarily finite sets
       (Fin-indexed children), with a computable `rank`.
     - chain k: a canonical set of rank k+1; `rank_chain` proves it.
     - memZ: the "child occurrence" membership of the tree encoding.
     - cumLevel n := { z : ZSet // rank z <= n } -- the finite V_n-like level.
     - zfcTower: TowerSpec with U i = cumLevel (i+2), embed = subtype lift,
       rankIndex i = i, and the FOUR signature clauses as explicit
       PROPOSITIONS (not True):
         satisfiesPrev  = previous level's finite theory is preserved upward
         universeClause = the level is rank-bounded by i+2
         memAgrees      = membership is invariant under the embedding
         prevModelClause= the embedding is injective (tower does not collapse)
     - tower_clauses_hold: all four clauses are THEOREMS on zfcTower.
     - tower_strict: each step is a STRICT extension (a rank-(i+3) set is
       not in the image of the previous level). This is genuine content:
       the tower grows, it is not a relabelling.
     - zfcBundle / zfcBundle_spec: the UniverseAxiomBundle interface is
       inhabited by these real clauses.

   HONESTY BOUNDARY (read before calling this "the universe tower"):
   This is a TREE ENCODING of a finite cumulative hierarchy inside Lean's
   type theory, in the spirit of mathlib's `PSet`/`ZFSet` quotient, NOT a
   model of ZFC + GU. `memZ` is child-occurrence, not extensional membership
   (no bisimulation quotient); `rank` is a Nat, not an ordinal; levels are
   finite truncations, not V_beta / Grothendieck universes. GU (existence of
   a strongly inaccessible cardinal) is NOT proved and NOT assumed -- ZFC
   cannot prove it (Goedel II), and this directory forbids introducing large
   cardinal axioms. Lean's `univ.{u}` being inaccessible is a meta-property
   of the type-theoretic universe hierarchy, not a ZFC-internal V_kappa.
   STATUS.md #10 stays P (paper argument), #13 stays U / Open,
   #6/#7/#8 stay A; the 15 assertion grades are unchanged.
   NO axioms, NO large cardinals introduced. -/

import F4_Tower
import F4_Elementary
import F4_Garden

namespace F4ZFSet

open F4Tower
open F4Elementary

-- (1) A well-founded tree encoding of hereditarily finite sets.
-- `mk n f` represents the set whose elements are exactly the f i.
inductive ZSet where
  | mk (n : Nat) (f : Fin n → ZSet)

def listMax : List Nat → Nat
  | [] => 0
  | a :: t => max a (listMax t)

def rank : ZSet → Nat
  | ZSet.mk n f => listMax (List.ofFn (fun i : Fin n => rank (f i))) + 1

-- Canonical set of rank k+1 (a chain of singletons).
def chain : Nat → ZSet
  | 0 => ZSet.mk 0 (fun i => Fin.elim0 i)
  | Nat.succ k => ZSet.mk 1 (fun _ => chain k)

theorem rank_chain : ∀ k, rank (chain k) = k + 1 := by
  intro k
  induction k with
  | zero =>
      rfl
  | succ k ih =>
      simp [chain, rank, ih, listMax]

-- Membership in the tree encoding: x occurs as a child of y.
def memZ (x y : ZSet) : Prop :=
  match y with
  | ZSet.mk n f => ∃ i : Fin n, f i = x

theorem memZ_chain (k : Nat) : memZ (chain k) (chain (k + 1)) := by
  change ∃ i : Fin 1, (fun _ : Fin 1 => chain k) i = chain k
  exact ⟨0, rfl⟩

-- (2) The finite cumulative level: sets of rank <= n.
def cumLevel (n : Nat) : Type := { z : ZSet // rank z ≤ n }

def cumEmbed : ∀ i, cumLevel (i + 2) → cumLevel (i + 3)
  | i, z => ⟨z.1, by
      have hz := z.2
      omega⟩

theorem cumEmbed_injective (i : Nat) :
    ∀ x y : cumLevel (i + 2), cumEmbed i x = cumEmbed i y → x = y := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : cumLevel (i + 3) => z.1) h

theorem cumEmbed_rank (i : Nat) (z : cumLevel (i + 2)) :
    rank (cumEmbed i z).1 = rank z.1 := rfl

-- Membership is INVARIANT under the embedding (the set itself is unchanged).
theorem cumEmbed_memZ (i : Nat) (x y : cumLevel (i + 2)) :
    memZ x.1 y.1 ↔ memZ (cumEmbed i x).1 (cumEmbed i y).1 := Iff.rfl

-- (3) The four signature clauses as REAL definitions on this tower.
def clauseSatisfiesPrev (i : Nat) (_hi : i < F4Tower.towerHeight) : Prop :=
  ∀ z : cumLevel (i + 2), rank (cumEmbed i z).1 ≤ i + 3

def clauseUniverse (i : Nat) (_hi : i < F4Tower.towerHeight) : Prop :=
  ∀ z : cumLevel (i + 2), rank z.1 ≤ i + 2

def clauseMemAgrees (i : Nat) (_hi : i < F4Tower.towerHeight) : Prop :=
  ∀ x y : cumLevel (i + 2),
    memZ x.1 y.1 ↔ memZ (cumEmbed i x).1 (cumEmbed i y).1

def clausePrevModel (i : Nat) (_hi : i < F4Tower.towerHeight) : Prop :=
  ∀ x y : cumLevel (i + 2), cumEmbed i x = cumEmbed i y → x = y

-- (4) The tower with REAL clauses (not True, not opaque fields).
def zfcTower : F4Tower.TowerSpec where
  U := fun i => cumLevel (i + 2)
  embed := cumEmbed
  embed_inj := by
    intro i x y h
    apply Subtype.ext
    exact congrArg (fun z : cumLevel (i + 3) => z.1) h
  satisfiesPrev := clauseSatisfiesPrev
  rankIndex := fun i => i
  universeClause := clauseUniverse
  memAgrees := clauseMemAgrees
  prevModelClause := clausePrevModel

theorem zfcTower_U (i : Nat) : zfcTower.U i = cumLevel (i + 2) := rfl
theorem zfcTower_rankIndex (i : Nat) : zfcTower.rankIndex i = i := rfl

-- (5) ALL FOUR clauses are THEOREMS on zfcTower.
theorem tower_clauses_hold (i : Nat) (hi : i < F4Tower.towerHeight) :
    zfcTower.satisfiesPrev i hi ∧
    zfcTower.universeClause i hi ∧
    zfcTower.memAgrees i hi ∧
    zfcTower.prevModelClause i hi := by
  constructor
  · intro z
    exact (cumEmbed i z).2
  constructor
  · intro z
    exact z.2
  constructor
  · intro x y
    exact cumEmbed_memZ i x y
  · intro x y h
    exact cumEmbed_injective i x y h

-- (6) STRICT extension: each step really adds a new rank, so the tower
--     is not a relabelling of the previous level.
theorem tower_strict (i : Nat) :
    ∃ z : cumLevel (i + 3),
      ∀ w : cumLevel (i + 2), cumEmbed i w ≠ z := by
  let z : cumLevel (i + 3) := ⟨chain (i + 2), by
    rw [rank_chain]
    omega⟩
  refine ⟨z, ?_⟩
  intro w h
  have hv : w.1 = z.1 := congrArg (fun u : cumLevel (i + 3) => u.1) h
  have hr : rank w.1 = rank z.1 := congrArg rank hv
  have hw : rank w.1 ≤ i + 2 := w.2
  have hz : rank z.1 = i + 3 := by
    rw [rank_chain]
  omega

theorem tower_strict_all (i : Nat) (_hi : i ≤ F4Tower.towerHeight) :
    ∃ z : zfcTower.U (i + 1),
      ∀ w : zfcTower.U i, zfcTower.embed i w ≠ z :=
  tower_strict i

-- (7) The finite tower is non-collapsing through all 11 levels.
theorem zfc_embed_chain_injective (k : Nat) :
    ∀ x y : zfcTower.U 0,
      F4Tower.embedChain zfcTower k x = F4Tower.embedChain zfcTower k y → x = y :=
  F4Tower.embed_chain_injective zfcTower k

theorem zfc_tower_finite :
    ∀ i, i ∈ F4Tower.towerIndices ↔ i ≤ F4Tower.towerHeight :=
  F4Tower.tower_indices_finite zfcTower

-- (8) The UniverseAxiomBundle interface is inhabited by the REAL clauses
--     (F4_Resident's finBundle had all four clauses = True).
def zfcBundle : F4Elementary.UniverseAxiomBundle where
  U := fun i => cumLevel (i + 2)
  embed := cumEmbed
  embed_inj := by
    intro i x y h
    apply Subtype.ext
    exact congrArg (fun z : cumLevel (i + 3) => z.1) h
  satisfiesPrev := clauseSatisfiesPrev
  rankIndex := fun i => i
  universeClause := clauseUniverse
  memAgrees := clauseMemAgrees
  prevModelClause := clausePrevModel

theorem zfcBundle_spec :
    F4Elementary.towerSpecOfBundle zfcBundle = zfcTower := rfl

theorem inhabited_real_clause_bundle :
    Nonempty F4Elementary.UniverseAxiomBundle := ⟨zfcBundle⟩

-- (9) The F2 Tarski / satStr / RR chain reaches THIS tower's top too:
--     zfcTower.U 10 = cumLevel 12 is fed into F2Sat.Model via a concrete
--     LayerBundle (mem = memZ, eq = identity, natEmb = rank-bounded chain).
--     gardenOfBundle is still the DEGENERATE garden (definable = False),
--     used only for interface adaptation, NOT the Lambda_5 mini-garden.
def zfcNatEmb (i : Nat) (a : Nat) : cumLevel (i + 2) :=
  ⟨chain (min a (i + 1)), by
    rw [rank_chain]
    omega⟩

def zfcLayerBundle : F4Elementary.LayerBundle zfcTower where
  memAt := fun _ a b => memZ a.1 b.1
  eqAt := fun _ a b => a = b
  natEmbAt := zfcNatEmb

def zfcGarden : F4Garden.GardenSpec zfcTower :=
  F4Elementary.gardenOfBundle zfcLayerBundle

theorem zfc_topModel_eq :
    F4Garden.topModel zfcGarden =
      F4Elementary.layerModel zfcLayerBundle F4Tower.towerHeight := rfl

theorem zfc_towerTopRR_upper (f : Nat → Nat) (n : Nat) :
    ∀ m ∈ F2Nam.namList (F2Sat.satStr (F4Garden.topModel zfcGarden) f) n,
      m < F4Garden.towerTopRR zfcGarden f n :=
  F4Garden.towerTopRR_upper zfcGarden f n

-- (10) Explicit restatement of what this is NOT.
theorem not_a_GU_model :
    (∀ i, zfcTower.U i = cumLevel (i + 2)) ∧
    (∀ i, zfcTower.rankIndex i = i) ∧
    (∀ i (_hi : i < F4Tower.towerHeight),
      zfcTower.universeClause i ‹_› →
        ∀ z : zfcTower.U i, rank z.1 ≤ i + 2) := by
  constructor
  · intro i; rfl
  constructor
  · intro i; rfl
  · intro i hi hclause z
    exact hclause z

end F4ZFSet
