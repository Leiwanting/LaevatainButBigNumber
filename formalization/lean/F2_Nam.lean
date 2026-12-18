/- F2_Nam.lean -- Stage F2 (abstract semantic interface) for Laevatain's Number
   Corresponds to DEFINITION.md section 2 (Nam_f(n), RR(f)(n)) and serves
   STATUS.md assertion #1 (RR(f)(n) uniquely exists) and #9 (finiteness of
   the Lambda_1--Lambda_3 fragment).

   IMPORTANT LIMIT: Sat_f is taken as an OPAQUE parameter (sat : Formula -> Nat -> Prop).
   The Tarski induction with "forall R over V" (DEFINITION.md section 1) and
   the O_f clause (section 2) are NOT implemented here. What is machine-checked
   is the finite-combinatorics half of #1: bounded formulas form a finite list,
   each formula names at most one number by the uniqueness condition, hence
   Nam_f(n) is a finite list and RR(f)(n) exists uniquely as its least strict
   upper bound (with the max-empty := 0 convention). -/

import F1_Syntax
import F1_Enum
import F1_EnumExact

namespace F2Nam

-- Opaque semantic parameter: sat phi m means V |=_f phi(m).
-- No Tarski clauses, no forall R, no set theory, no oracle graph here.
def UniqueNames (sat : Formula → Nat → Prop) (phi : Formula) (m : Nat) : Prop :=
  sat phi m ∧ ∀ m', sat phi m' → m' = m

-- For a formula satisfying the uniqueness condition, recover its unique
-- witness; the choice is classical but the result is unique.
noncomputable def namedBy (sat : Formula → Nat → Prop) (phi : Formula) : Option Nat := by
  classical
  exact if h : ∃ m, UniqueNames sat phi m then some (Classical.choose h) else none

theorem namedBy_eq_some (sat : Formula → Nat → Prop) (phi : Formula) (m : Nat) :
    namedBy sat phi = some m ↔ UniqueNames sat phi m := by
  by_cases h : ∃ m, UniqueNames sat phi m
  · simp [namedBy, h]
    constructor
    · intro heq
      rw [← heq]
      exact Classical.choose_spec h
    · intro hu
      have hc : Classical.choose h = m := by
        exact ((Classical.choose_spec h).2 m hu.1).symm
      simp [hc]
  · simp [namedBy, h]
    intro hu
    exact (h ⟨m, hu⟩).elim

-- Nam_f(n) as a finite List: the EXACT |phi| <= n candidate set
-- (F1EnumExact.formulasExact), filtered by "uniquely names some m".
-- Earlier this used formulasUpto n, a finite SUPERSET by symbol count;
-- DEFINITION.md §2 bounds |phi| by symbol WEIGHT, so the exact set is
-- required for Nam_f(n) to match the written definition.
noncomputable def namList (sat : Formula → Nat → Prop) (n : Nat) : List Nat :=
  (F1EnumExact.formulasExact n).filterMap (namedBy sat)

theorem mem_namList (sat : Formula → Nat → Prop) (n : Nat) (m : Nat) :
    m ∈ namList sat n ↔ ∃ phi ∈ F1EnumExact.formulasExact n, UniqueNames sat phi m := by
  unfold namList
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨phi, hphi, heq⟩
    exact ⟨phi, hphi, (namedBy_eq_some sat phi m).1 heq⟩
  · rintro ⟨phi, hphi, hu⟩
    exact ⟨phi, hphi, (namedBy_eq_some sat phi m).2 hu⟩

-- DEFINITION.md §2, verbatim as a checked equivalence:
-- m ∈ Nam_f(n) iff some formula with |phi| <= n uniquely names m.
theorem namList_exact (sat : Formula → Nat → Prop) (n : Nat) (m : Nat) :
    m ∈ namList sat n ↔ ∃ phi, size phi ≤ n ∧ UniqueNames sat phi m := by
  rw [mem_namList]
  constructor
  · rintro ⟨phi, hphi, hu⟩
    exact ⟨phi, (F1EnumExact.mem_formulasExact n phi).1 hphi, hu⟩
  · rintro ⟨phi, hlen, hu⟩
    exact ⟨phi, (F1EnumExact.mem_formulasExact n phi).2 hlen, hu⟩

-- Every size-bounded formula with the uniqueness condition contributes
-- its witness to namList.
theorem size_bounded_named (sat : Formula → Nat → Prop) (n : Nat)
    (phi : Formula) (m : Nat) (hlen : size phi ≤ n)
    (hu : UniqueNames sat phi m) : m ∈ namList sat n :=
  (namList_exact sat n m).2 ⟨phi, hlen, hu⟩

def listMax : List Nat → Nat
  | [] => 0
  | a :: t => Nat.max a (listMax t)

theorem le_listMax (l : List Nat) : ∀ m ∈ l, m ≤ listMax l := by
  induction l with
  | nil => simp [listMax]
  | cons a t ih =>
      intro m hm
      simp [listMax] at hm ⊢
      rcases hm with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih m hm) (Nat.le_max_right _ _)

theorem listMax_le_pred (l : List Nat) (N : Nat) (h : ∀ m ∈ l, m < N) :
    listMax l ≤ N - 1 := by
  induction l with
  | nil => simp [listMax]
  | cons a t ih =>
      simp [listMax, Nat.max_le]
      constructor
      · have ha := h a (by simp)
        omega
      · apply ih
        intro m hm
        exact h m (by simp [hm])

-- RR(f)(n) := 1 + max Nam_f(n)   (max empty := 0), following DEFINITION.md §2.
noncomputable def RR (sat : Formula → Nat → Prop) (n : Nat) : Nat :=
  listMax (namList sat n) + 1

def RRUpper (sat : Formula → Nat → Prop) (n : Nat) (N : Nat) : Prop :=
  0 < N ∧ ∀ m ∈ namList sat n, m < N

theorem RR_upper (sat : Formula → Nat → Prop) (n : Nat) :
    ∀ m ∈ namList sat n, m < RR sat n := by
  intro m hm
  have h := le_listMax (namList sat n) m hm
  simp [RR]
  omega

theorem RR_is_upper (sat : Formula → Nat → Prop) (n : Nat) :
    RRUpper sat n (RR sat n) := by
  refine ⟨?_, RR_upper sat n⟩
  simp [RR]

-- Least strict upper bound (among positive N; the +1 convention makes
-- RR = 1 on the empty name set).
theorem RR_minimal (sat : Formula → Nat → Prop) (n : Nat) (N : Nat)
    (h : RRUpper sat n N) : RR sat n ≤ N := by
  have hNpos : 0 < N := h.1
  have hle : listMax (namList sat n) ≤ N - 1 :=
    listMax_le_pred (namList sat n) N h.2
  unfold RR
  omega

-- STATUS.md #1 (finite-combinatorics part): RR(f)(n) exists uniquely.
theorem RR_exists_unique (sat : Formula → Nat → Prop) (n : Nat) :
    ∃ N, RRUpper sat n N ∧
         (∀ N', RRUpper sat n N' → N ≤ N') ∧
         (∀ N', RRUpper sat n N' →
            (∀ N'', RRUpper sat n N'' → N' ≤ N'') → N' = N) := by
  refine ⟨RR sat n, RR_is_upper sat n, RR_minimal sat n, ?_⟩
  intro N hN hmin
  have h1 : N ≤ RR sat n := hmin (RR sat n) (RR_is_upper sat n)
  have h2 : RR sat n ≤ N := RR_minimal sat n N hN
  omega

end F2Nam
