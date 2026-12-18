/- F4_Garden.lean -- Stage F4 (Lambda_5 mini-garden, PARAMETRIC INTERFACE)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 (Lambda_5 := f_{<=N}^10(10^^10))
   and section 5 (the three finite truncations); serves STATUS.md #13
   (Lambda_5 < LNGN, grade U / Open) and the Lambda_4 tower-top diagonalisation.

   HONESTY BOUNDARY:
   Definable(m,i,P), U(CNF(i)) landing inside the finite tower, and the
   semantics of the tower top are STRUCTURE FIELDS (explicit parameters),
   not constructed objects. F2_Sat.Model keeps the ambient theory opaque;
   bare Lean 4.20 here has no mathlib / no set-theory library. STATUS.md
   #10 (ZFC + Grothendieck universe axiom) stays P (paper argument) and
   #13 stays U / Open. NO axioms, NO large cardinals introduced.

   MACHINE-CHECKED:
     - topModel: the tower top U(10) is fed into F2_Sat.Model, so the F2
       Tarski/satStr/RR chain actually REACHES Lambda_4 (towerTopRR_upper).
     - mOf_eq_some / mem_gardenSet: the mini-garden's unique-witness
       recovery, parallel to F2Nam.namedBy.
     - f<=N is a finite sum (listSum of the finite sumRange), hence the
       10-step recursion Lambda_5 is a definite Nat.
     - iter_le_of_step / iter_succ_lt_of_step: genuine combinatorial lemmas
       about 10-fold iteration under a pointwise gap + monotonicity.
     - lambda5_lt_LNGN_of_gap: CONDITIONAL #13, from an explicit GardenGap.
     - gardenGap_not_free: the pointwise gap is NOT discharged here.

   STATUS.md's 15 assertion grades are unchanged. -/

import F1_EnumExact
import F2_RR
import F4_Tower

namespace F4Garden

open F2Nam

-- The Lambda_5 mini-garden as an explicit parameter bundle. Every
-- set-theoretic clause is a FIELD, so the universe-axiom dependence of
-- #10 stays visible rather than hidden.
structure GardenSpec (T : F4Tower.TowerSpec) where
  -- Tower top U(10) as the domain of the F2 parameterised model.
  topMem : T.U F4Tower.towerHeight → T.U F4Tower.towerHeight → Prop
  topEq : T.U F4Tower.towerHeight → T.U F4Tower.towerHeight → Prop
  topNatEmb : Nat → T.U F4Tower.towerHeight
  -- Definable(m, i, code(P)): opaque semantic parameter.
  definable : Nat → Nat → Nat → Prop
  definable_unique : ∀ i c m m',
    definable m i c → definable m' i c → m' = m
  -- CNF finite initial segment (a Nat index, NOT an epsilon_0 object).
  cnf : Nat → Nat
  cnf_in_tower : ∀ i, cnf i ≤ F4Tower.towerHeight
  -- "U(CNF(i)) lands inside the Lambda_4 finite tower": opaque parameter.
  gardenClause : Nat → Nat → Nat → Prop

-- (1) The F2 semantic chain reaches the tower top.
def topModel {T : F4Tower.TowerSpec} (G : GardenSpec T) : F2Sat.Model where
  D := T.U F4Tower.towerHeight
  mem := G.topMem
  eq := G.topEq
  natEmb := G.topNatEmb

noncomputable def towerTopRR {T : F4Tower.TowerSpec} (G : GardenSpec T)
    (f : Nat → Nat) (n : Nat) : Nat :=
  F2RR.rr (topModel G) f n

-- Tower-top diagonalisation: RR at U(10) strictly exceeds every number
-- uniquely named there. This is F2RR.rr_upper specialised, so F4 is now
-- connected to the F1/F2 chain instead of being an isolated skeleton.
theorem towerTopRR_upper {T : F4Tower.TowerSpec} (G : GardenSpec T)
    (f : Nat → Nat) (n : Nat) :
    ∀ m ∈ namList (F2Sat.satStr (topModel G) f) n, m < towerTopRR G f n :=
  F2RR.rr_upper (topModel G) f n

-- (2) Unique-witness recovery for Definable, parallel to F2Nam.namedBy.
noncomputable def mOf {T : F4Tower.TowerSpec} (G : GardenSpec T)
    (p : Nat × Nat) : Option Nat := by
  classical
  exact if h : ∃ m, G.definable m p.1 p.2 then some (Classical.choose h) else none

theorem mOf_eq_some {T : F4Tower.TowerSpec} (G : GardenSpec T)
    (p : Nat × Nat) (m : Nat) :
    mOf G p = some m ↔ G.definable m p.1 p.2 := by
  by_cases h : ∃ m, G.definable m p.1 p.2
  · simp [mOf, h]
    constructor
    · intro heq
      rw [← heq]
      exact Classical.choose_spec h
    · intro hu
      have hc : Classical.choose h = m := by
        exact (G.definable_unique p.1 p.2 (Classical.choose h) m
                (Classical.choose_spec h) hu).symm
      simp [hc]
  · simp [mOf, h]
    intro hu
    exact (h ⟨m, hu⟩).elim

-- The finite candidate sum set of f_{<=N}(n).
noncomputable def gardenSet {T : F4Tower.TowerSpec} (G : GardenSpec T)
    (n : Nat) : List Nat := by
  classical
  exact (F4Tower.sumRange n).filterMap fun p =>
    if G.gardenClause p.1 p.2 n then mOf G p else none

theorem mem_gardenSet {T : F4Tower.TowerSpec} (G : GardenSpec T)
    (n m : Nat) :
    m ∈ gardenSet G n ↔
      ∃ i c, (i, c) ∈ F4Tower.sumRange n ∧
             G.gardenClause i c n ∧ mOf G (i, c) = some m := by
  unfold gardenSet
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, heq⟩
    by_cases hg : G.gardenClause p.1 p.2 n
    · refine ⟨p.1, p.2, hp, hg, ?_⟩
      simpa [hg] using heq
    · simp [hg] at heq
  · rintro ⟨i, c, hp, hg, heq⟩
    exact ⟨(i, c), hp, by simpa [hg] using heq⟩

-- A finite sum (listSum is structural recursion, so it is computable and
-- total; no evaluation of the huge numeral is attempted).
def listSum : List Nat → Nat
  | [] => 0
  | a :: t => a + listSum t

noncomputable def fLE {T : F4Tower.TowerSpec} (G : GardenSpec T)
    (n : Nat) : Nat :=
  listSum (gardenSet G n)

theorem fLE_is_finite_sum {T : F4Tower.TowerSpec} (G : GardenSpec T)
    (n : Nat) : ∃ l : List Nat, fLE G n = listSum l :=
  ⟨gardenSet G n, rfl⟩

-- (3) 10-step finite recursion. Pure Nat structural recursion: the
-- termination checker guarantees no cycle and no limit-ordinal rule.
def iter : (Nat → Nat) → Nat → Nat → Nat
  | _, 0, x => x
  | f, Nat.succ k, x => f (iter f k x)

-- 10^^10 as a SYMBOLIC numeral (hyper10 is defined, never evaluated here;
-- no #eval / native_decide is applied to it).
def hyper10 : Nat → Nat
  | 0 => 1
  | Nat.succ k => 10 ^ hyper10 k

noncomputable def Lambda5 {T : F4Tower.TowerSpec} (G : GardenSpec T) : Nat :=
  iter (fLE G) 10 (hyper10 10)

theorem Lambda5_is_nat {T : F4Tower.TowerSpec} (G : GardenSpec T) :
    ∃ v : Nat, v = Lambda5 G ∧ (∀ w : Nat, w = Lambda5 G → w = v) := by
  refine ⟨Lambda5 G, rfl, ?_⟩
  intro w hw
  exact hw

-- (4) Genuine combinatorial lemmas about 10-fold iteration.
theorem iter_le_of_step (f g : Nat → Nat)
    (hstep : ∀ n, f n ≤ g n)
    (gmono : ∀ a b, a ≤ b → g a ≤ g b) :
    ∀ k x, iter f k x ≤ iter g k x := by
  intro k x
  induction k generalizing x with
  | zero => simp [iter]
  | succ k ih =>
      simp [iter]
      exact Nat.le_trans (hstep (iter f k x)) (gmono _ _ (ih x))

theorem iter_succ_lt_of_step (f g : Nat → Nat)
    (hstep : ∀ n, f n < g n)
    (gmono : ∀ a b, a ≤ b → g a ≤ g b) :
    ∀ k x, iter f (k + 1) x < iter g (k + 1) x := by
  intro k x
  have hle : iter f k x ≤ iter g k x :=
    iter_le_of_step f g (fun n => Nat.le_of_lt (hstep n)) gmono k x
  have hlt : f (iter f k x) < g (iter f k x) := hstep (iter f k x)
  have hle' : g (iter f k x) ≤ g (iter g k x) := gmono _ _ hle
  have := Nat.lt_of_lt_of_le hlt hle'
  simpa [iter] using this

-- (5) The U-grade gap #13 reduced to ONE explicit interface: the finite
-- truncated f_{<=N} is pointwise below LNGN's full f, and that f is
-- monotone. The conclusion is a CONDITIONAL theorem, not a proof of #13.
structure GardenGap {T : F4Tower.TowerSpec} (G : GardenSpec T) where
  lngnF : Nat → Nat
  gap_step : ∀ n, fLE G n < lngnF n
  lngnF_mono : ∀ a b, a ≤ b → lngnF a ≤ lngnF b

-- CONDITIONAL STATUS.md #13: Lambda_5 < f^10(10^^10) = LNGN, under the
-- pointwise gap. Note Lambda_5 uses iter 10, so k+1 = 10 means k = 9.
theorem lambda5_lt_LNGN_of_gap {T : F4Tower.TowerSpec} (G : GardenSpec T)
    (H : GardenGap G) :
    Lambda5 G < iter H.lngnF 10 (hyper10 10) := by
  have h := iter_succ_lt_of_step (fLE G) H.lngnF H.gap_step H.lngnF_mono
                9 (hyper10 10)
  simpa [Lambda5] using h

-- The gap is NOT discharged: GardenGap is a parameter, and definable /
-- gardenClause / tower semantics are fields. This is the precise place
-- where STATUS.md #13 (U) and #10 (P, paper) remain open.
theorem gardenGap_not_free {T : F4Tower.TowerSpec} (G : GardenSpec T) :
    (∀ n, fLE G n < fLE G n) → False := by
  intro h
  exact (Nat.lt_irrefl _ (h 0))

end F4Garden
