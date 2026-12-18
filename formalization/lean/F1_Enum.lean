/- F1_Enum.lean -- Stage F1 (enumeration completeness)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 1 (symbol counting) and section 2
   ("only finitely many formulas of length <= n"); serves STATUS.md
   assertion #1 and the F1 exit criterion.
   NO Sat, NO oracle semantics, NO set theory, NO axioms. -/

import F1_Syntax
import F1_Assign

namespace F1Enum

theorem symSize_pos (s : Sym) : 1 ≤ Sym.symSize s := by
  cases s <;> simp [Sym.symSize]

theorem length_le_size (phi : Formula) : phi.length ≤ size phi := by
  induction phi with
  | nil => simp [size]
  | cons s t ih =>
      simp [size]
      have h := symSize_pos s
      omega

-- words a k enumerates exactly the length-k words over alphabet a.
theorem mem_words (a : List Sym) (k : Nat) (phi : Formula) :
    phi ∈ words a k ↔ phi.length = k ∧ ∀ s ∈ phi, s ∈ a := by
  induction k generalizing phi with
  | zero =>
      constructor
      · intro h
        simp [words] at h
        subst phi
        simp
      · rintro ⟨hlen, _⟩
        have heq : phi = [] := by
          cases phi <;> simp_all
        simp [words, heq]
  | succ k ih =>
      constructor
      · intro h
        simp [words] at h
        rcases h with ⟨s, hs, w, hw, hweq⟩
        have hw' := (ih w).1 hw
        rcases hw' with ⟨hlen, hall⟩
        subst phi
        constructor
        · simp [hlen]
        · intro x hx
          simp at hx
          rcases hx with rfl | hx
          · exact hs
          · exact hall x hx
      · rintro ⟨hlen, hall⟩
        cases phi with
        | nil => simp at hlen
        | cons s t =>
            have hs : s ∈ a := hall s (by simp)
            have ht : ∀ x ∈ t, x ∈ a := by
              intro x hx
              exact hall x (by simp [hx])
            have hlen' : t.length = k := by
              simp at hlen
              omega
            have hw : t ∈ words a k := (ih t).2 ⟨hlen', ht⟩
            simp [words]
            exact ⟨hs, hw⟩

-- Every size-bounded formula is enumerated by formulasUpto.
-- (The converse is NOT claimed: formulasUpto is a finite superset, which
--  is sufficient for the finiteness argument in F2_Nam.lean.)
theorem size_mem_formulasUpto (n : Nat) (phi : Formula) (h : size phi ≤ n) :
    phi ∈ formulasUpto n := by
  have hlen : phi.length ≤ n := Nat.le_trans (length_le_size phi) h
  have hall : ∀ s ∈ phi, s ∈ symsUpto n := by
    intro s hs
    apply symsUpto_spec
    have hle := F1Assign.symSize_le_size_of_mem phi s hs
    omega
  have hw : phi ∈ words (symsUpto n) phi.length :=
    (mem_words (symsUpto n) phi.length phi).2 ⟨rfl, hall⟩
  unfold formulasUpto
  simp only [List.mem_flatMap, List.mem_range]
  exact ⟨phi.length, by omega, hw⟩

-- formulasUpto n is a finite List (built by flatMap over List.range), so it
-- already IS a finite candidate set; no Finset/mathlib dependency needed.
-- F2_Nam.lean uses this List directly to build Nam_f(n) and RR(f)(n).

end F1Enum
