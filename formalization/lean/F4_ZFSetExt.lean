/- F4_ZFSetExt.lean -- Stage F4 (extensional membership on the cumulative tower)
   for Laevatain's Number.

   This file is the direct result of studying mathlib4 v4.20.0's
   `Mathlib/SetTheory/ZFC/PSet.lean` and `Mathlib/SetTheory/ZFC/Basic.lean`
   (the two source files supplied by the contributor, byte-identical to the
   local v4.20.0 checkout). It replicates the STRUCTURE of mathlib's
   `PSet.Equiv` / `PSet.Mem` / `Quotient.lift₂` / `ZFSet.ext` on the finite
   tree encoding `ZSet` of F4_ZFSet.lean, WITHOUT importing Mathlib (bare
   Lean 4.20.0 only, no axioms, no holes).

   WHAT IS NEW (machine-checked):
     - zEquiv : structural bisimulation on ZSet (same shape as PSet.Equiv).
     - zEquiv_refl / zEquiv_symm / zEquiv_trans / zSetoid.
     - memZE : extensional membership "y is bisimilar to a child of x"
               (same shape as PSet.Mem), replacing F4_ZFSet.memZ's raw
               "child occurrence".
     - memZE_congr_left / memZE_congr_right : membership respects bisimulation
               (same shape as PSet.Mem.congr_right).
     - memZE_ext : extensionality (same shape as PSet.Mem.ext).
     - ZSetQ := Quotient zSetoid, MemQ via Quotient.lift₂ with a real
               well-definedness proof, extQ : the ZFC extensionality axiom on
               the quotient (same shape as ZFSet.ext).
   HONESTY BOUNDARY: this upgrades the tower's "membership agrees" clause
   from child-occurrence to EXTENSIONAL membership, closing one of the
   explicit gaps named in F4_ZFSet.lean's header. It is STILL a finite tree
   encoding, NOT a model of ZFC + GU: `rank` is a Nat, levels are finite
   truncations cumLevel, there is no ordinal-indexed V_beta, and GU
   (existence of a strongly inaccessible cardinal) is neither proved nor
   assumed (ZFC cannot prove it by Goedel II; this directory forbids large
   cardinal axioms). mathlib's `Cardinal.univ_inaccessible` is a meta-property
   of the type-theoretic universe hierarchy, not a ZFC-internal V_kappa.
   STATUS.md #10 stays P, #13 stays U, #6/#7/#8 stay A; the 15 assertion
   grades are unchanged. NO axioms introduced. -/

import F4_ZFSet

namespace F4ZFSetExt

open F4ZFSet

-- (1) Structural bisimulation, exactly the shape of PSet.Equiv:
--     (∀ a, ∃ b, Equiv (A a) (B b)) ∧ (∀ b, ∃ a, Equiv (A a) (B b))
def zEquiv : ZSet → ZSet → Prop
  | ZSet.mk n f, ZSet.mk m g =>
      (∀ i : Fin n, ∃ j : Fin m, zEquiv (f i) (g j)) ∧
      (∀ j : Fin m, ∃ i : Fin n, zEquiv (f i) (g j))

theorem zEquiv_refl : ∀ x : ZSet, zEquiv x x
  | ZSet.mk _ f =>
      ⟨fun i => ⟨i, zEquiv_refl (f i)⟩,
       fun i => ⟨i, zEquiv_refl (f i)⟩⟩

theorem zEquiv_symm : ∀ {x y : ZSet}, zEquiv x y → zEquiv y x
  | ZSet.mk _ _, ZSet.mk _ _, ⟨fg, gf⟩ =>
      ⟨fun b =>
          let ⟨a, ha⟩ := gf b
          ⟨a, zEquiv_symm ha⟩,
       fun a =>
          let ⟨b, hb⟩ := fg a
          ⟨b, zEquiv_symm hb⟩⟩

theorem zEquiv_trans : ∀ {x y z : ZSet}, zEquiv x y → zEquiv y z → zEquiv x z
  | ZSet.mk _ _, ZSet.mk _ _, ZSet.mk _ _, ⟨fg, gf⟩, ⟨gh, hg⟩ =>
      ⟨fun a =>
          let ⟨b, ab⟩ := fg a
          let ⟨c, bc⟩ := gh b
          ⟨c, zEquiv_trans ab bc⟩,
       fun c =>
          let ⟨b, cb⟩ := hg c
          let ⟨a, ba⟩ := gf b
          ⟨a, zEquiv_trans ba cb⟩⟩

def zSetoid : Setoid ZSet where
  r := zEquiv
  iseqv := ⟨zEquiv_refl, @zEquiv_symm, @zEquiv_trans⟩

instance instSetoidZSet : Setoid ZSet := zSetoid

-- (2) Extensional membership, the shape of PSet.Mem:
--     y ∈ x iff y is bisimilar to some child of x.
def memZE (y : ZSet) (x : ZSet) : Prop :=
  match x with
  | ZSet.mk n f => ∃ i : Fin n, zEquiv y (f i)

theorem memZE_mk (n : Nat) (f : Fin n → ZSet) (i : Fin n) :
    memZE (f i) (ZSet.mk n f) := ⟨i, zEquiv_refl (f i)⟩

theorem memZE_congr_right {x x' : ZSet} (hxx' : zEquiv x x') (w : ZSet) :
    memZE w x ↔ memZE w x' := by
  cases x with
  | mk n f =>
      cases x' with
      | mk m g =>
          change (∃ i : Fin n, zEquiv w (f i)) ↔ (∃ j : Fin m, zEquiv w (g j))
          constructor
          · rintro ⟨i, hi⟩
            obtain ⟨j, hij⟩ := hxx'.1 i
            exact ⟨j, zEquiv_trans hi hij⟩
          · rintro ⟨j, hj⟩
            obtain ⟨i, hji⟩ := hxx'.2 j
            exact ⟨i, zEquiv_trans hj (zEquiv_symm hji)⟩

theorem memZE_congr_left {w w' : ZSet} (hww' : zEquiv w w') (x : ZSet) :
    memZE w x ↔ memZE w' x := by
  cases x with
  | mk n f =>
      change (∃ i : Fin n, zEquiv w (f i)) ↔ (∃ i : Fin n, zEquiv w' (f i))
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, zEquiv_trans (zEquiv_symm hww') hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, zEquiv_trans hww' hi⟩

theorem memZE_ext {x y : ZSet} (h : ∀ w : ZSet, memZE w x ↔ memZE w y) :
    zEquiv x y := by
  cases x with
  | mk n f =>
      cases y with
      | mk m g =>
          constructor
          · intro i
            rcases (h (f i)).1 (memZE_mk n f i) with ⟨j, hij⟩
            exact ⟨j, hij⟩
          · intro j
            rcases (h (g j)).2 (memZE_mk m g j) with ⟨i, hji⟩
            exact ⟨i, zEquiv_symm hji⟩

-- (3) The quotient, the shape of Basic.lean's
--     `def ZFSet := Quotient PSet.setoid` and
--     `protected def Mem := Quotient.lift₂ (· ∈ ·) ...`.
def ZSetQ := Quotient zSetoid

def mkQ (z : ZSet) : ZSetQ := Quotient.mk' z

theorem mkQ_eq (x y : ZSet) : mkQ x = mkQ y ↔ zEquiv x y :=
  ⟨fun h => Quotient.exact (s := zSetoid) h,
   fun h => Quotient.sound (s := zSetoid) h⟩

def MemQ : ZSetQ → ZSetQ → Prop :=
  Quotient.lift₂ (fun y x => memZE y x)
    (fun _ x w' _ hww' hxx' =>
      propext ((memZE_congr_left hww' x).trans (memZE_congr_right hxx' w')))

theorem memQ_mk {y x : ZSet} :
    MemQ (mkQ y) (mkQ x) ↔ memZE y x := by
  rfl

-- (4) ZFC extensionality on the quotient, the shape of Basic.lean's
--     `@[ext] theorem ZFSet.ext`.
theorem extQ {x y : ZSetQ} (h : ∀ w : ZSetQ, MemQ w x ↔ MemQ w y) : x = y := by
  induction x using Quotient.inductionOn with
  | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
          apply Quotient.sound
          apply memZE_ext
          intro w
          simpa only [memQ_mk] using h (mkQ w)

theorem MemQ_welldefined (w x w' x' : ZSet)
    (hww' : zEquiv w w') (hxx' : zEquiv x x') :
    memZE w x ↔ memZE w' x' :=
  (memZE_congr_left hww' x).trans (memZE_congr_right hxx' w')

-- (5) Every quotient element has a representative in the finite encoding.
theorem quotient_rep (q : ZSetQ) : ∃ z : ZSet, mkQ z = q := by
  induction q using Quotient.inductionOn with
  | h z => exact ⟨z, rfl⟩

end F4ZFSetExt
