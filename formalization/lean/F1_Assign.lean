/- F1_Assign.lean -- Stage F1 (variable assignment / index bound)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 1 (variables x_i are ONE symbol,
   but their Goedel code and weight depend on i) and section 2;
   serves STATUS.md assertion #1 (finiteness of bounded formulas).
   NO Sat, NO oracle semantics, NO set theory, NO axioms. -/

import F1_Syntax

namespace F1Assign

-- The variable indices occurring in a formula.
def varsOf : Formula → List Nat
  | [] => []
  | Sym.var i :: t => i :: varsOf t
  | _ :: t => varsOf t

theorem mem_varsOf (phi : Formula) (i : Nat) :
    i ∈ varsOf phi ↔ Sym.var i ∈ phi := by
  induction phi with
  | nil => simp [varsOf]
  | cons s t ih =>
      cases s <;> simp [varsOf, ih]

-- Assignment-like consistency: under a length bound, every occurring
-- variable index is bounded by n. This is the reason only finitely many
-- variable symbols are available at budget n.
theorem symSize_le_size_of_mem (phi : Formula) (s : Sym) (hs : s ∈ phi) :
    Sym.symSize s ≤ size phi := by
  induction phi with
  | nil => simp at hs
  | cons a t ih =>
      simp [size] at hs ⊢
      rcases hs with rfl | ht
      · omega
      · have h := ih ht
        omega

theorem var_bound_of_size (phi : Formula) (n : Nat) (h : size phi ≤ n) :
    ∀ i ∈ varsOf phi, i < n := by
  intro i hi
  rw [mem_varsOf] at hi
  have hsym := symSize_le_size_of_mem phi (Sym.var i) hi
  have hle : Sym.symSize (Sym.var i) ≤ n := Nat.le_trans hsym h
  simp [Sym.symSize] at hle
  omega

-- The Goedel code grows with the index, so bounded indices give a
-- bounded code segment (used by F1_Enum's finite alphabet enumeration).
theorem code_var_bound (n : Nat) (i : Nat) (h : Sym.symSize (Sym.var i) ≤ n) :
    Sym.code (Sym.var i) ≤ 9 + 2 * n := by
  simp [Sym.symSize, Sym.code] at h ⊢
  omega

end F1Assign
