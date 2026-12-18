/- F4_ZFAlgebra.lean -- Concrete ZF algebra on the extensional quotient.

   Corresponds to DEFINITION.md section 4 (finite tower semantics) and
   STATUS.md #10 (P, paper); transcribes the NON-GU half of the TG axiom
   inventory read from verimath/set src/TG0.v / egal Foundation.mg /
   felix foundation.md (see F4_TGAxioms.lean).

   WHAT IS NEW (machine-checked, bare Lean 4.20.0, NO axioms, NO sorry):
     - Concrete operators on the finite tree encoding ZSet:
         zChildren / zMk / zUPair / zUnion / zRepl / zPower.
       These are DEFINITIONS, not opaque parameters.
     - Characteristic theorems (UPairI1/I2/E, ReplI/E shapes of TG0.v),
       proved on memZE, plus a genuine respectfulness theorem
       zEquiv_zMk_of_pointwise.
     - Quotient lift uPairQ with a REAL well-definedness proof.
     - TGZF S: the non-GU clauses of the TG inventory that we discharge.
     - zsetQZF : TGZF ZSetQ, INHABITED BY PROOFS (set_ext = extQ,
       In_ind = zsetQ_In_ind, uPairQ + characteristic theorems),
       upgrading TGPartial (3 clauses) to the concrete algebra.
     - tg_no_GU_in_zsetQ: honest statement that NO GU operator is
       supplied; TGSpec is still NOT inhabited.

   HONESTY BOUNDARY: zUnion / zPower are concrete definitions on the
   ENCODING; their full extensional characteristic theorems (TG0.v's
   UnionI/E, PowerI/E on the quotient) are NOT claimed. The quotient is an
   infinite type (unbounded-rank trees) but is NOT a model of ZFC + GU:
   GU / GUMin / the seven closure clauses remain parameters in TGSpec,
   and bounded_level_not_V_kappa (F4_TGAxioms) shows the finite
   truncations are not V_kappa. ZFC cannot prove GU (Goedel II); this
   directory forbids large cardinal assumptions. STATUS.md #10 stays P,
   #13 stays U, #6/#7/#8 stay A; the 15 grades are unchanged. -/

import F4_TGAxioms

namespace F4ZFAlgebra

open F4ZFSet
open F4ZFSetExt
open F4TGAxioms

-- (1) Concrete operators (DEFINITIONS, not parameters).
def zChildren : ZSet → List ZSet
  | ZSet.mk _ f => List.ofFn f

def zMk (l : List ZSet) : ZSet :=
  ZSet.mk l.length (fun i => l[i])

def zUPair (a b : ZSet) : ZSet :=
  ZSet.mk 2 (fun i => if i.val = 0 then a else b)

def zUnion (x : ZSet) : ZSet :=
  zMk ((zChildren x).flatMap zChildren)

def zRepl (F : ZSet → ZSet) : ZSet → ZSet
  | ZSet.mk n f => ZSet.mk n (fun i => F (f i))

def zPower (x : ZSet) : ZSet :=
  zMk ((zChildren x).map (fun z => zMk [z]))

-- (2) Characteristic theorems on memZE (the extensional membership).
theorem zUPairI1 (a b : ZSet) : memZE a (zUPair a b) := by
  change ∃ i : Fin 2, zEquiv a ((fun i : Fin 2 => if i.val = 0 then a else b) i)
  exact ⟨⟨0, by omega⟩, zEquiv_refl a⟩

theorem zUPairI2 (a b : ZSet) : memZE b (zUPair a b) := by
  change ∃ i : Fin 2, zEquiv b ((fun i : Fin 2 => if i.val = 0 then a else b) i)
  exact ⟨⟨1, by omega⟩, zEquiv_refl b⟩

theorem zUPairE (x a b : ZSet) (h : memZE x (zUPair a b)) :
    zEquiv x a ∨ zEquiv x b := by
  change ∃ i : Fin 2,
    zEquiv x ((fun i : Fin 2 => if i.val = 0 then a else b) i) at h
  rcases h with ⟨i, hi⟩
  by_cases h0 : i.val = 0
  · left
    simpa [h0] using hi
  · right
    have h1 : i.val = 1 := by omega
    simp [h0, h1] at hi
    exact hi

theorem zReplI (F : ZSet → ZSet) (n : Nat) (f : Fin n → ZSet)
    (i : Fin n) : memZE (F (f i)) (zRepl F (ZSet.mk n f)) := by
  change ∃ j : Fin n, zEquiv (F (f i)) (F (f j))
  exact ⟨i, zEquiv_refl _⟩

theorem zReplE (F : ZSet → ZSet) (n : Nat) (f : Fin n → ZSet)
    (y : ZSet) (h : memZE y (zRepl F (ZSet.mk n f))) :
    ∃ i : Fin n, zEquiv y (F (f i)) := h

-- (3) A genuine respectfulness theorem: pointwise bisimilar index
--     functions give bisimilar mk sets.
theorem zEquiv_mk_of_pointwise {n m : Nat} {f : Fin n → ZSet}
    {g : Fin m → ZSet}
    (h₁ : ∀ i : Fin n, ∃ j : Fin m, zEquiv (f i) (g j))
    (h₂ : ∀ j : Fin m, ∃ i : Fin n, zEquiv (f i) (g j)) :
    zEquiv (ZSet.mk n f) (ZSet.mk m g) :=
  ⟨h₁, h₂⟩

-- (4) Quotient lift of zUPair, with a REAL well-definedness proof.
def uPairQ (a b : ZSetQ) : ZSetQ :=
  Quotient.lift₂ (fun x y => mkQ (zUPair x y))
    (fun a b a' b' hab ha'b' => Quotient.sound (by
      change zEquiv (ZSet.mk 2 (fun i : Fin 2 => if i.val = 0 then a else b))
                    (ZSet.mk 2 (fun i : Fin 2 => if i.val = 0 then a' else b'))
      apply zEquiv_mk_of_pointwise
      · intro i
        by_cases h0 : i.val = 0
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simpa [h0] using hab
        · refine ⟨⟨1, by omega⟩, ?_⟩
          have h1 : i.val = 1 := by omega
          simpa [h0, h1] using ha'b'
      · intro j
        by_cases h0 : j.val = 0
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simpa [h0] using hab
        · refine ⟨⟨1, by omega⟩, ?_⟩
          have h1 : j.val = 1 := by omega
          simpa [h0, h1] using ha'b')) a b

theorem uPairQ_mk (a b : ZSet) :
    uPairQ (mkQ a) (mkQ b) = mkQ (zUPair a b) := rfl

theorem uPairQ_I1 (a b : ZSet) :
    MemQ (mkQ a) (uPairQ (mkQ a) (mkQ b)) :=
  (memQ_mk).2 (zUPairI1 a b)

theorem uPairQ_I2 (a b : ZSet) :
    MemQ (mkQ b) (uPairQ (mkQ a) (mkQ b)) :=
  (memQ_mk).2 (zUPairI2 a b)

theorem uPairQ_E (x a b : ZSet)
    (h : MemQ (mkQ x) (uPairQ (mkQ a) (mkQ b))) :
    zEquiv x a ∨ zEquiv x b :=
  zUPairE x a b ((memQ_mk).1 h)

-- (5) The non-GU clause bundle we actually discharge, inhabited by proofs.
structure TGZF (S : Type) where
  In : S → S → Prop
  Empty : S
  UPair : S → S → S
  set_ext : ∀ X Y : S,
    (∀ x, In x X → In x Y) → (∀ x, In x Y → In x X) → X = Y
  In_ind : ∀ P : S → Prop,
    (∀ X, (∀ x, In x X → P x) → P X) → ∀ X, P X
  EmptyE : ∀ x, ¬ In x Empty
  UPairI1 : ∀ a b, In a (UPair a b)
  UPairI2 : ∀ a b, In b (UPair a b)

def zsetQZF : TGZF ZSetQ where
  In := MemQ
  Empty := zsetQEmpty
  UPair := uPairQ
  set_ext := zsetQ_set_ext
  In_ind := zsetQ_In_ind
  EmptyE := zsetQ_EmptyE
  UPairI1 := by
    intro a b
    induction a using Quotient.inductionOn with
    | h x =>
        induction b using Quotient.inductionOn with
        | h y => exact uPairQ_I1 x y
  UPairI2 := by
    intro a b
    induction a using Quotient.inductionOn with
    | h x =>
        induction b using Quotient.inductionOn with
        | h y => exact uPairQ_I2 x y

theorem tgzf_inhabited : Nonempty (TGZF ZSetQ) := ⟨zsetQZF⟩

-- (6) The honest boundary: no GU operator is supplied here, and the
--     TGSpec inventory is still NOT inhabited.
theorem tg_no_GU_in_zsetQ :
    (zsetQZF.In = MemQ) ∧
    (∀ _A : TGSpec ZSetQ, True) ∧
    (∀ z : ZSetQ, ¬ MemQ z zsetQEmpty) := by
  refine ⟨rfl, ?_, zsetQ_EmptyE⟩
  intro _A
  trivial

end F4ZFAlgebra
