/- F3_Lambda23Sem.lean -- Stage F3 (Lambda_2 / Lambda_3 semantic interface)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 ("each layer does one Rayo-style
   diagonalisation within the same 10^100 symbol budget", Lambda_2 finite
   symbol segment Sigma_2, Lambda_3 finite Henkin instances Theta) and
   section 3; serves STATUS.md #1 and #9 at the Lambda_2 / Lambda_3 level.

   WHY THIS FILE EXISTS: F3_Lambda123.lean formalised ONLY the syntactic
   side of Lambda_2 / Lambda_3 (finite alphabets Sym2 / Sym3, Goedel codes,
   enumerations). It never gave them a name set, an RR, or the "previous
   layer is an interpretable fragment" link. Meanwhile F4_Garden.lean fed
   the tower top into F2Sat.Model, so Lambda_4 had a semantic interface
   while Lambda_2/3 did not. This file closes that asymmetry.

   MACHINE-CHECKED:
     - symSize3_sym3OfSym / liftTo3_size: injecting Lambda_1 formulas into
       the Lambda_3 alphabet has ZERO budget overhead (K = 0 for this map).
     - formulas3Exact / mem_formulas3Exact / formulas3Upto_strict_superset:
       the EXACT |phi| <= n set (by symbol weight), same convention as
       F1_EnumExact.lean; the finite superset is again strictly larger.
     - UniqueNames3 / namedBy3 / namList3 / namList3_exact / RR3:
       the Lambda_3 name set is finite and RR3(f)(n) exists uniquely.
     - Sem3: the PARAMETRIC semantic interface. sat is an opaque field
       (the denotations of c_i / F_i / R_i / Theta(n) are NOT constructed),
       and embeds is the "Lambda_1 is an interpretable fragment" clause.
     - namList3_mono_of_embeds / RR3_mono_of_embeds: name-set inclusion and
       RR non-decrease with NO budget shift (because liftTo3 is zero-cost).
     - namList3_budget_mono / RR3_budget_mono: budget monotonicity.
     - layerBudget = 10^100: DEFINITION.md section 4's common budget as a
       checked constant (never evaluated).

   NOT PROVED / HONESTY BOUNDARY: the denotations of Sigma_2 / Theta and
   the theory they satisfy are fields, not theorems. Sem3.embeds is a
   STRUCTURE FIELD (explicit parameter, NOT an axiom), so the Lambda_1 ->
   Lambda_3 monotonicity is conditional on it. STATUS.md's 15 assertion
   grades are unchanged; #9 has a code counterpart but is not upgraded.
   NO axioms, NO large cardinals. -/

import F2_Sat
import F2_Nam
import F3_Lambda123
import F1_EnumExact
import F3_Monotonicity

namespace F3Lambda23Sem

open F2Nam

abbrev Formula3 := F3Lambda123.Formula3

-- (1) The Lambda_1 -> Lambda_3 injection has ZERO size overhead.
theorem symSize3_sym3OfSym (s : Sym) :
    F3Lambda123.symSize3 (F3Lambda123.sym3OfSym s) = Sym.symSize s := by
  cases s <;> simp [F3Lambda123.sym3OfSym, F3Lambda123.symSize3,
                    F3Lambda123.symSize2, Sym.symSize]

theorem liftTo3_size (phi : Formula) :
    F3Lambda123.size3 (F3Lambda123.liftTo3 phi) = size phi := by
  induction phi with
  | nil => simp [F3Lambda123.liftTo3, F3Lambda123.size3, size]
  | cons s t ih =>
      simp [F3Lambda123.liftTo3] at ih ⊢
      simp [F3Lambda123.size3, size, ih, symSize3_sym3OfSym]

-- (2) Exact |phi| <= n candidate set for the Lambda_3 alphabet.
def formulas3Exact (n : Nat) : List Formula3 :=
  (F3Lambda123.formulas3Upto n).filter (fun phi => decide (F3Lambda123.size3 phi ≤ n))

theorem mem_formulas3Exact (n : Nat) (phi : Formula3) :
    phi ∈ formulas3Exact n ↔ F3Lambda123.size3 phi ≤ n := by
  unfold formulas3Exact
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨F3Lambda123.size3_mem_formulas3Upto n phi h, h⟩

theorem formulas3Exact_subset (n : Nat) (phi : Formula3)
    (h : phi ∈ formulas3Exact n) : phi ∈ F3Lambda123.formulas3Upto n :=
  (List.mem_filter.mp h).1

-- The finite superset is again STRICT: two x_1's have 2 symbols but
-- weight 4, so they are in formulas3Upto 2 though 4 <= 2 is false.
theorem formulas3Upto_strict_superset :
    ∃ (n : Nat) (phi : Formula3),
      phi ∈ F3Lambda123.formulas3Upto n ∧ ¬ F3Lambda123.size3 phi ≤ n := by
  refine ⟨2, [F3Lambda123.Sym3.sig2 (F3Lambda123.Sym2.base (Sym.var 1)),
              F3Lambda123.Sym3.sig2 (F3Lambda123.Sym2.base (Sym.var 1))], ?_, ?_⟩
  · native_decide
  · native_decide

-- (3) Name set at the Lambda_3 level, parallel to F2Nam.
def UniqueNames3 (sat : Formula3 → Nat → Prop) (phi : Formula3) (m : Nat) : Prop :=
  sat phi m ∧ ∀ m', sat phi m' → m' = m

noncomputable def namedBy3 (sat : Formula3 → Nat → Prop) (phi : Formula3) : Option Nat := by
  classical
  exact if h : ∃ m, UniqueNames3 sat phi m then some (Classical.choose h) else none

theorem namedBy3_eq_some (sat : Formula3 → Nat → Prop) (phi : Formula3) (m : Nat) :
    namedBy3 sat phi = some m ↔ UniqueNames3 sat phi m := by
  by_cases h : ∃ m, UniqueNames3 sat phi m
  · simp [namedBy3, h]
    constructor
    · intro heq
      rw [← heq]
      exact Classical.choose_spec h
    · intro hu
      have hc : Classical.choose h = m := by
        exact ((Classical.choose_spec h).2 m hu.1).symm
      simp [hc]
  · simp [namedBy3, h]
    intro hu
    exact (h ⟨m, hu⟩).elim

noncomputable def namList3 (sat : Formula3 → Nat → Prop) (n : Nat) : List Nat :=
  (formulas3Exact n).filterMap (namedBy3 sat)

theorem mem_namList3 (sat : Formula3 → Nat → Prop) (n : Nat) (m : Nat) :
    m ∈ namList3 sat n ↔ ∃ phi ∈ formulas3Exact n, UniqueNames3 sat phi m := by
  unfold namList3
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨phi, hphi, heq⟩
    exact ⟨phi, hphi, (namedBy3_eq_some sat phi m).1 heq⟩
  · rintro ⟨phi, hphi, hu⟩
    exact ⟨phi, hphi, (namedBy3_eq_some sat phi m).2 hu⟩

-- DEFINITION.md section 2's Nam_f(n) at the Lambda_3 alphabet, as a
-- machine-checked equivalence.
theorem namList3_exact (sat : Formula3 → Nat → Prop) (n : Nat) (m : Nat) :
    m ∈ namList3 sat n ↔
      ∃ phi, F3Lambda123.size3 phi ≤ n ∧ UniqueNames3 sat phi m := by
  rw [mem_namList3]
  constructor
  · rintro ⟨phi, hphi, hu⟩
    exact ⟨phi, (mem_formulas3Exact n phi).1 hphi, hu⟩
  · rintro ⟨phi, hlen, hu⟩
    exact ⟨phi, (mem_formulas3Exact n phi).2 hlen, hu⟩

theorem size3_bounded_named (sat : Formula3 → Nat → Prop) (n : Nat)
    (phi : Formula3) (m : Nat) (hlen : F3Lambda123.size3 phi ≤ n)
    (hu : UniqueNames3 sat phi m) : m ∈ namList3 sat n :=
  (namList3_exact sat n m).2 ⟨phi, hlen, hu⟩

-- RR3 := 1 + max Nam_3(n)  (max empty := 0), same convention as F2Nam.RR.
noncomputable def RR3 (sat : Formula3 → Nat → Prop) (n : Nat) : Nat :=
  listMax (namList3 sat n) + 1

def RRUpper3 (sat : Formula3 → Nat → Prop) (n : Nat) (N : Nat) : Prop :=
  0 < N ∧ ∀ m ∈ namList3 sat n, m < N

theorem RR3_upper (sat : Formula3 → Nat → Prop) (n : Nat) :
    ∀ m ∈ namList3 sat n, m < RR3 sat n := by
  intro m hm
  have h := le_listMax (namList3 sat n) m hm
  simp [RR3]
  omega

theorem RR3_is_upper (sat : Formula3 → Nat → Prop) (n : Nat) :
    RRUpper3 sat n (RR3 sat n) := by
  refine ⟨?_, RR3_upper sat n⟩
  simp [RR3]

theorem RR3_minimal (sat : Formula3 → Nat → Prop) (n : Nat) (N : Nat)
    (h : RRUpper3 sat n N) : RR3 sat n ≤ N := by
  have hNpos : 0 < N := h.1
  have hle : listMax (namList3 sat n) ≤ N - 1 :=
    listMax_le_pred (namList3 sat n) N h.2
  unfold RR3
  omega

-- #1 at the Lambda_3 level: RR3(f)(n) exists uniquely.
theorem RR3_exists_unique (sat : Formula3 → Nat → Prop) (n : Nat) :
    ∃ N, RRUpper3 sat n N ∧
         (∀ N', RRUpper3 sat n N' → N ≤ N') ∧
         (∀ N', RRUpper3 sat n N' →
            (∀ N'', RRUpper3 sat n N'' → N' ≤ N'') → N' = N) := by
  refine ⟨RR3 sat n, RR3_is_upper sat n, RR3_minimal sat n, ?_⟩
  intro N hN hmin
  have h1 : N ≤ RR3 sat n := hmin (RR3 sat n) (RR3_is_upper sat n)
  have h2 : RR3 sat n ≤ N := RR3_minimal sat n N hN
  omega

-- (4) The PARAMETRIC semantic interface for Lambda_2 / Lambda_3.
-- sat is opaque: the denotations of c_i / F_i / R_i / Theta(n), and the
-- theory they satisfy, are NOT constructed here (that would need a model
-- of the ambient theory). embeds is DEFINITION.md section 4's
-- "previous layer as an interpretable fragment", kept as a FIELD so the
-- dependence is visible rather than hidden.
structure Sem3 (M : F2Sat.Model) (f : Nat → Nat) where
  sat : Formula3 → Nat → Prop
  embeds : ∀ (phi : Formula) (m : Nat),
    UniqueNames (F2Sat.satStr M f) phi m →
    UniqueNames3 sat (F3Lambda123.liftTo3 phi) m

-- Name-set inclusion with NO budget shift (liftTo3 is zero-cost).
theorem namList3_mono_of_embeds {M : F2Sat.Model} {f : Nat → Nat}
    (S : Sem3 M f) (n : Nat) :
    ∀ m, m ∈ namList (F2Sat.satStr M f) n → m ∈ namList3 S.sat n := by
  intro m hm
  have hm' := (namList_exact (F2Sat.satStr M f) n m).1 hm
  rcases hm' with ⟨phi, hlen, hu⟩
  apply (namList3_exact S.sat n m).2
  refine ⟨F3Lambda123.liftTo3 phi, ?_, S.embeds phi m hu⟩
  rw [liftTo3_size]
  exact hlen

-- The Lambda_1 -> Lambda_3 step: RR cannot decrease, with K = 0.
-- Contrast F3Interpretation.RR_mono_via, which needs a budget shift K;
-- here the injection is weight-preserving, so no shift is needed.
theorem RR3_mono_of_embeds {M : F2Sat.Model} {f : Nat → Nat}
    (S : Sem3 M f) (n : Nat) :
    RR (F2Sat.satStr M f) n ≤ RR3 S.sat n := by
  have hle := F3Monotonicity.listMax_mono_of_subset
                (namList (F2Sat.satStr M f) n) (namList3 S.sat n)
                (namList3_mono_of_embeds S n)
  unfold RR3 RR
  omega

-- (5) Budget monotonicity at the Lambda_3 level.
theorem namList3_budget_mono (sat : Formula3 → Nat → Prop) (n n' : Nat)
    (h : n ≤ n') : ∀ m, m ∈ namList3 sat n → m ∈ namList3 sat n' := by
  intro m hm
  have hm' := (namList3_exact sat n m).1 hm
  rcases hm' with ⟨phi, hlen, hu⟩
  exact (namList3_exact sat n' m).2 ⟨phi, Nat.le_trans hlen h, hu⟩

theorem RR3_budget_mono (sat : Formula3 → Nat → Prop) (n n' : Nat)
    (h : n ≤ n') : RR3 sat n ≤ RR3 sat n' := by
  have hle := F3Monotonicity.listMax_mono_of_subset
                (namList3 sat n) (namList3 sat n')
                (namList3_budget_mono sat n n' h)
  unfold RR3
  omega

-- (6) DEFINITION.md section 4's common symbol budget as a checked
-- constant. Never evaluated: no #eval / native_decide on this numeral.
def layerBudget : Nat := 10 ^ 100

theorem RR3_at_layerBudget (sat : Formula3 → Nat → Prop) :
    ∃ N, RRUpper3 sat layerBudget N :=
  ⟨RR3 sat layerBudget, RR3_is_upper sat layerBudget⟩

-- One Rayo-style diagonalisation per layer, in machine-checked form.
theorem layer_diagonalisation (sat : Formula3 → Nat → Prop) :
    ∀ m ∈ namList3 sat layerBudget, m < RR3 sat layerBudget :=
  RR3_upper sat layerBudget

-- (7) The strictness gap for the Lambda_1 -> Lambda_3 alphabet step.
-- DEFINITION.md section 4 claims Lambda_1 < Lambda_2 < Lambda_3; here the
-- needed "new formula names a number past the old maximum" is reduced to
-- ONE explicit interface, parallel to F3Monotonicity.DiagonalGain.
def DiagonalGain3 {M : F2Sat.Model} {f : Nat → Nat}
    (S : Sem3 M f) (n : Nat) : Prop :=
  ∃ (phi : Formula3) (m : Nat),
    F3Lambda123.size3 phi ≤ n ∧ UniqueNames3 S.sat phi m ∧
    listMax (namList (F2Sat.satStr M f) n) < m

-- CONDITIONAL strict Lambda_1 < Lambda_3 (RR level), with NO budget shift.
theorem RR3_strict_of_gain3 {M : F2Sat.Model} {f : Nat → Nat}
    (S : Sem3 M f) (n : Nat) (_h : ∀ m, m ∈ namList (F2Sat.satStr M f) n →
                                      m ∈ namList3 S.sat n)
    (g : DiagonalGain3 S n) :
    RR (F2Sat.satStr M f) n < RR3 S.sat n := by
  rcases g with ⟨phi, m, hlen, hu, hbig⟩
  have hm' : m ∈ namList3 S.sat n := (namList3_exact S.sat n m).2 ⟨phi, hlen, hu⟩
  have hle : m ≤ listMax (namList3 S.sat n) := le_listMax _ m hm'
  unfold RR3 RR
  omega

-- Non-vacuity is NOT re-proved here: constructing a concrete Sem3 whose
-- Lambda_1 semantics is empty would require fixing a full F2Sat.Model plus
-- an f making satStr empty, which is a model-level (not combinatorial)
-- task. The isomorphic non-vacuity examples already exist in
-- F3Monotonicity.toy_gain / toy_strict and
-- F3Interpretation.toy_gain_via / toy_RR_strict_via. DiagonalGain3 is
-- therefore an honest unconstructed interface, exactly like
-- F3Interpretation.GardenGap. This does NOT prove DEFINITION.md section 4's
-- Lambda_1 < Lambda_2 < Lambda_3 chain, and STATUS.md #9 / #6 / #7 / #8
-- grades are unchanged.

end F3Lambda23Sem
