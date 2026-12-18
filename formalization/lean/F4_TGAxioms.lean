/- F4_TGAxioms.lean -- The GU axiom inventory, checked against our tower.

   Source of the inventory (three repositories supplied by the contributor,
   all unpacked and read locally; byte-identical to their GitHub masters):
     * verimath/set  src/TG0.v  (Coq `Module Type TG`): Parameter set, In,
       Empty, UPair, Union, Repl, Power; Axiom set_ext, In_ind, EmptyE,
       UPairI1/I2/E, UnionI/E, ReplI/E, PowerI/E; Parameter GU : set->set;
       Axiom GUIn, GUTrans, GUUPair, GUPower, GUUnion, GURepl, GUMin.
     * theoremprover-museum/egal  formaldocs/Foundation.mg: Parameter
       UnivOf : set->set; Axiom UnivOf_In, UnivOf_TransSet,
       UnivOf_ZF_closed, UnivOf_Min. src/mgcheck.ml hardcodes the four
       UnivOf_* axiom ids under "These are hardcoded axioms".
     * felixprover/felix  docs/foundation.md + library/prelude.tex:
       \cumul{A} is the LEAST universe; universe_contains,
       universe_transitive, universe_union_closed, universe_power_closed,
       universe_replacement_closed, universe_minimal, universe_nested.
       "compiled manifest, not a source-axiom file, is the authority".

   WHAT THIS FILE DOES (machine-checked, bare Lean 4.20.0):
     - TGSpec S: the ENTIRE TG axiom inventory transcribed as STRUCTURE
       FIELDS (parameters), NOT as `axiom` declarations. This is the honest
       way to state "GU is an axiom" inside this repository.
     - tg_GUIn_is_given: the existence of a universe for every set is
       literally a FIELD, not a theorem proved from the other clauses.
     - TGPartial S: the three clauses our cumulative tower really proves:
       extensionality, membership well-foundedness (In_ind), empty set.
     - zsetQPartial: constructs TGPartial on ZSetQ using the REAL theorems
       extQ / quotient-induction / memZE, so the partial inventory is
       inhabited by proofs, not by parameters.
     - bounded_level_not_V_kappa: a genuine gap theorem -- every cumLevel is
       rank-bounded and misses a set of the next rank, so a finite
       truncation is not an ordinal-indexed V_kappa.
     - tower_clauses_cover: the four zfcTower clauses are theorems
       (tower_clauses_hold), aligning with the TG inventory.

   HONESTY BOUNDARY: we do NOT inhabit TGSpec S for any S, and we do NOT
   add any `axiom`. TG = ZFC + Tarski's axiom A == a proper class of
   strongly inaccessible cardinals; ZFC cannot prove GU exists (Goedel II).
   These three repositories assume it as foundation; we may only write it
   as an explicit parameter. STATUS.md #10 stays P, #13 stays U,
   #6/#7/#8 stay A; the 15 assertion grades are unchanged. -/

import F4_ZFSetExt

namespace F4TGAxioms

open F4ZFSet
open F4ZFSetExt

-- (1) The TG axiom inventory, transcribed from TG0.v / Foundation.mg /
--     felix foundation.md. Every clause is a FIELD (parameter).
structure TGSpec (S : Type) where
  In : S → S → Prop
  Empty : S
  UPair : S → S → S
  Union : S → S
  Power : S → S
  Repl : (S → S) → S → S
  GU : S → S
  set_ext : ∀ X Y : S,
    (∀ x, In x X → In x Y) → (∀ x, In x Y → In x X) → X = Y
  In_ind : ∀ P : S → Prop,
    (∀ X, (∀ x, In x X → P x) → P X) → ∀ X, P X
  EmptyE : ∀ x, ¬ In x Empty
  UPairI1 : ∀ y z, In y (UPair y z)
  UPairI2 : ∀ y z, In z (UPair y z)
  UPairE : ∀ x y z, In x (UPair y z) → x = y ∨ x = z
  UnionI : ∀ X x Y, In x Y → In Y X → In x (Union X)
  UnionE : ∀ X x, In x (Union X) → ∃ Y, In x Y ∧ In Y X
  ReplI : ∀ X F x, In x X → In (F x) (Repl F X)
  ReplE : ∀ X F y, In y (Repl F X) → ∃ x, In x X ∧ y = F x
  PowerI : ∀ X Y, (∀ x, In x Y → In x X) → In Y (Power X)
  PowerE : ∀ X Y, In Y (Power X) → ∀ x, In x Y → In x X
  GUIn : ∀ N, In N (GU N)
  GUTrans : ∀ N X Y, In X (GU N) → In Y X → In Y (GU N)
  GUUPair : ∀ N X Y, In X (GU N) → In Y (GU N) → In (UPair X Y) (GU N)
  GUPower : ∀ N X, In X (GU N) → In (Power X) (GU N)
  GUUnion : ∀ N X, In X (GU N) → In (Union X) (GU N)
  GURepl : ∀ N X F, In X (GU N) →
    (∀ x, In x X → In (F x) (GU N)) → In (Repl F X) (GU N)
  GUMin : ∀ N U, In N U →
    (∀ X Y, In X U → In Y X → In Y U) →
    (∀ X Y, In X U → In Y U → In (UPair X Y) U) →
    (∀ X, In X U → In (Power X) U) →
    (∀ X, In X U → In (Union X) U) →
    (∀ X F, In X U → (∀ x, In x X → In (F x) U) → In (Repl F X) U) →
    (∀ x, In x (GU N) → In x U)

-- (2) The precise statement "GU is an axiom, not a theorem": the existence
--     of a Grothendieck universe containing N is literally a field.
theorem tg_GUIn_is_given (A : TGSpec S) : ∀ N : S, A.In N (A.GU N) :=
  A.GUIn

theorem tg_GU_is_primitive (A : TGSpec S) : ∃ f : S → S, ∀ N, A.In N (f N) :=
  ⟨A.GU, A.GUIn⟩

-- (3) The three clauses our tower actually PROVES.
structure TGPartial (S : Type) where
  In : S → S → Prop
  Empty : S
  set_ext : ∀ X Y : S,
    (∀ x, In x X → In x Y) → (∀ x, In x Y → In x X) → X = Y
  In_ind : ∀ P : S → Prop,
    (∀ X, (∀ x, In x X → P x) → P X) → ∀ X, P X
  EmptyE : ∀ x, ¬ In x Empty

-- Well-founded induction over the tree encoding, with respectfulness for
-- the bisimulation (the tree is quotiented in ZSetQ).
theorem zset_In_ind_respects (P : ZSet → Prop)
    (hP : ∀ a b, zEquiv a b → P a → P b)
    (step : ∀ x, (∀ y, memZE y x → P y) → P x) : ∀ x, P x := by
  intro x
  induction x using ZSet.recOn with
  | mk n f ih =>
      apply step
      intro y hy
      rcases hy with ⟨i, hEq⟩
      exact hP (f i) y (zEquiv_symm hEq) (ih i)

theorem zsetQ_In_ind (P : ZSetQ → Prop)
    (step : ∀ x, (∀ y, MemQ y x → P y) → P x) : ∀ x, P x := by
  intro q
  induction q using Quotient.inductionOn with
  | h z =>
      have hP : ∀ a b, zEquiv a b → P (mkQ a) → P (mkQ b) := by
        intro a b hab hpa
        have he : mkQ a = mkQ b := (mkQ_eq a b).2 hab
        simpa [he] using hpa
      apply zset_In_ind_respects (fun z => P (mkQ z)) hP
      intro x hx
      apply step
      intro y hy
      induction y using Quotient.inductionOn with
      | h yz =>
          exact hx yz ((memQ_mk).1 hy)

theorem zsetQ_set_ext (x y : ZSetQ)
    (h1 : ∀ w, MemQ w x → MemQ w y)
    (h2 : ∀ w, MemQ w y → MemQ w x) : x = y :=
  extQ (fun w => ⟨h1 w, h2 w⟩)

def zsetQEmpty : ZSetQ := mkQ (chain 0)

theorem zsetQ_EmptyE : ∀ x : ZSetQ, ¬ MemQ x zsetQEmpty := by
  intro x hx
  induction x using Quotient.inductionOn with
  | h y =>
      have hm : memZE y (chain 0) := (memQ_mk).1 hx
      rcases hm with ⟨i, _⟩
      exact Fin.elim0 i

def zsetQPartial : TGPartial ZSetQ where
  In := MemQ
  Empty := zsetQEmpty
  set_ext := zsetQ_set_ext
  In_ind := zsetQ_In_ind
  EmptyE := zsetQ_EmptyE

theorem tg_partial_inhabited : Nonempty (TGPartial ZSetQ) := ⟨zsetQPartial⟩

-- (4) The genuine gap: a bounded rank level misses the next rank, so it is
--     NOT an ordinal-indexed V_kappa / Grothendieck universe.
theorem bounded_level_not_V_kappa (i : Nat) :
    ∃ z : ZSet, rank z = i + 3 ∧
      ∀ w : cumLevel (i + 2), w.1 ≠ z := by
  refine ⟨chain (i + 2), rank_chain (i + 2), ?_⟩
  intro w hw
  have hr : rank w.1 = rank (chain (i + 2)) := congrArg rank hw
  rw [rank_chain] at hr
  have hw := w.2
  omega

theorem cumLevel_rank_bounded (i : Nat) (z : cumLevel (i + 2)) :
    rank z.1 ≤ i + 2 := z.2

-- (5) Our tower's four signature clauses are THEOREMS, and they align with
--     the TG inventory as follows (the alignment is stated, not smuggled):
--       clauseUniverse     <-> GUIn          (containment, but bounded by Nat)
--       clauseSatisfiesPrev<-> GUMin         (preservation upward, not minimality)
--       clauseMemAgrees    <-> set_ext       (membership invariance)
--       clausePrevModel    <-> In_ind        (embedding does not collapse)
theorem tower_clauses_cover (i : Nat) (hi : i < F4Tower.towerHeight) :
    zfcTower.satisfiesPrev i hi ∧
    zfcTower.universeClause i hi ∧
    zfcTower.memAgrees i hi ∧
    zfcTower.prevModelClause i hi :=
  tower_clauses_hold i hi

-- (6) Explicit non-claim: TGSpec is NOT inhabited here, and the gap between
--     what we proved (TGPartial) and the full inventory is the GU clauses.
theorem tgspec_gu_clauses_are_parameters (A : TGSpec S) :
    (∀ N, A.In N (A.GU N)) ∧
    (∀ N X, A.In X (A.GU N) → A.In (A.Power X) (A.GU N)) ∧
    (∀ N X, A.In X (A.GU N) → A.In (A.Union X) (A.GU N)) :=
  ⟨A.GUIn, A.GUPower, A.GUUnion⟩

end F4TGAxioms
