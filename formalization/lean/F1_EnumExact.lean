/- F1_EnumExact.lean -- Stage F1 (exact bounded formula set)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 1 (symbol counting: |phi| <= n)
   and section 2 ("only finitely many formulas of length <= n"); serves
   STATUS.md assertion #1 and the F1 exit criterion.

   WHY THIS FILE EXISTS: F1_Enum.formulasUpto n enumerates words of SYMBOL
   COUNT <= n over symsUpto n. But DEFINITION.md's |phi| counts SYMBOL WEIGHTS
   (Sym.symSize), and a word of k <= n symbols can have size > n. So
   "phi ∈ formulasUpto n <-> size phi <= n" is FALSE (see the counterexample
   theorem below); formulasUpto is only a finite SUPERSET. This file closes
   that gap by filtering to the exact |phi| <= n set. NO axioms, NO semantics. -/

import F1_Syntax
import F1_Enum

namespace F1EnumExact

-- Reverse direction of the alphabet enumeration: the finite alphabet at
-- budget n contains only symbols whose weight is within budget.
theorem symsUpto_bound (n : Nat) (s : Sym) (h : s ∈ symsUpto n) :
    Sym.symSize s ≤ n := by
  cases n with
  | zero => simp [symsUpto] at h
  | succ k =>
      cases s <;> simp [symsUpto, fixedSyms, Sym.symSize] at h ⊢
      · rw [in_varSyms] at h
        omega

theorem symsUpto_spec_iff (n : Nat) (s : Sym) :
    s ∈ symsUpto n ↔ Sym.symSize s ≤ n :=
  ⟨symsUpto_bound n s, symsUpto_spec n s⟩

-- The exact candidate set: |phi| = sum of symbol weights <= n.
def formulasExact (n : Nat) : List Formula :=
  (formulasUpto n).filter (fun phi => size phi ≤ n)

theorem mem_formulasExact (n : Nat) (phi : Formula) :
    phi ∈ formulasExact n ↔ size phi ≤ n := by
  unfold formulasExact
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨F1Enum.size_mem_formulasUpto n phi h, h⟩

-- formulasExact is a finite List (filter of a finite List), which is all
-- the finiteness argument in F2 needs.
theorem formulasExact_subset (n : Nat) (phi : Formula)
    (h : phi ∈ formulasExact n) : phi ∈ formulasUpto n :=
  (List.mem_filter.mp h).1

-- The naive converse really is false: the finite superset is strict.
-- [Sym.var 1; Sym.var 1] has 2 symbols (<= 2) but size 4 (> 2).
theorem formulasUpto_strict_superset :
    ∃ (n : Nat) (phi : Formula), phi ∈ formulasUpto n ∧ ¬ size phi ≤ n := by
  refine ⟨2, [Sym.var 1, Sym.var 1], ?_, ?_⟩
  · native_decide
  · native_decide

-- Consequence: the exact set is nonempty-tolerant but still finite, and
-- every size-bounded formula is in it (the other half of mem_formulasExact).
theorem size_mem_formulasExact (n : Nat) (phi : Formula)
    (h : size phi ≤ n) : phi ∈ formulasExact n :=
  (mem_formulasExact n phi).2 h

end F1EnumExact
