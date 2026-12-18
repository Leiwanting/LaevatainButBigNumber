/- F3_Hierarchy.lean -- Stage F3 (finite hierarchy, Lambda_1)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 3 (finite Rayo hierarchy, L = R_10(10^100))
   and serves STATUS.md assertions #2, #3, #9.
   NO ordinal-indexed layers: the recursion is 10 finite steps only.
   NO set theory construction, NO axioms, NO large cardinals. -/

import F2_RR

namespace F3Hierarchy

open F2Sat

-- One step of the hierarchy: the RR operator applied through the
-- concrete semantics whose oracle is the graph of f.
noncomputable def RRf (M : F2Sat.Model) (f : Nat → Nat) : Nat → Nat :=
  F2RR.rr M f

-- R_0 := id_N, R_{k+1} := RR(R_k). Structural recursion on k:
-- the termination checker guarantees no cycle, no limit-ordinal rule,
-- and that each step depends only on the previously defined function.
noncomputable def Rk (M : F2Sat.Model) : Nat → (Nat → Nat)
  | 0 => id
  | Nat.succ k => RRf M (Rk M k)

theorem Rk_zero (M : F2Sat.Model) : Rk M 0 = id := rfl

theorem Rk_succ (M : F2Sat.Model) (k : Nat) :
    Rk M (k + 1) = RRf M (Rk M k) := by
  simp [Rk]

-- #2: each finite layer is a total function, hence well-defined.
theorem Rk_is_fun (M : F2Sat.Model) (k : Nat) :
    ∃ g : Nat → Nat, g = Rk M k := ⟨Rk M k, rfl⟩

-- #3: L is a definite natural number (the value is not computed;
-- F2RR.rr is noncomputable because Nam_f uses classical choice).
noncomputable def L (M : F2Sat.Model) : Nat := Rk M 10 (10 ^ 100)

theorem L_is_nat (M : F2Sat.Model) :
    ∃ v : Nat, v = L M ∧ (∀ w : Nat, w = L M → w = v) := by
  refine ⟨L M, rfl, ?_⟩
  intro w hw
  exact hw

theorem L_eq (M : F2Sat.Model) :
    L M = RRf M (Rk M 9) (10 ^ 100) := by
  simp [L, Rk]

-- Expanded form of DEFINITION.md §3: exactly ten RR applications.
theorem L_expanded (M : F2Sat.Model) :
    L M = (RRf M (RRf M (RRf M (RRf M (RRf M (RRf M (RRf M (RRf M (RRf M (RRf M id)))))))))) (10 ^ 100) := by
  rfl

end F3Hierarchy
