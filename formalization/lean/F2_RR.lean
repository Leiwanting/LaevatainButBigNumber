/- F2_RR.lean -- Stage F2 (closing the semantic half of #1)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 2 (Nam_f(n), RR(f)(n)) and
   STATUS.md assertion #1.

   F2_Nam.lean proved the finite-combinatorics half with Sat_f opaque.
   F2_Sat.lean supplied concrete Tarski semantics satStr. This file
   instantiates the former with the latter, giving RR(f)(n) as the least
   strict upper bound of the concretely-defined Nam_f(n), plus the bridge
   theorem showing every formSize-bounded AST formula is covered. -/

import F1_Enum
import F2_Nam
import F2_Sat

namespace F2RR

-- RR(f)(n) for the concrete oracle semantics of DEFINITION.md §2.
noncomputable def rr (M : F2Sat.Model) (f : Nat → Nat) : Nat → Nat :=
  F2Nam.RR (F2Sat.satStr M f)

theorem rr_upper (M : F2Sat.Model) (f : Nat → Nat) (n : Nat) :
    ∀ m ∈ F2Nam.namList (F2Sat.satStr M f) n, m < rr M f n :=
  F2Nam.RR_upper (F2Sat.satStr M f) n

theorem rr_is_upper (M : F2Sat.Model) (f : Nat → Nat) (n : Nat) :
    F2Nam.RRUpper (F2Sat.satStr M f) n (rr M f n) :=
  F2Nam.RR_is_upper (F2Sat.satStr M f) n

theorem rr_minimal (M : F2Sat.Model) (f : Nat → Nat) (n : Nat) (N : Nat)
    (h : F2Nam.RRUpper (F2Sat.satStr M f) n N) : rr M f n ≤ N :=
  F2Nam.RR_minimal (F2Sat.satStr M f) n N h

-- STATUS.md #1 (semantic half closed): RR(f)(n) exists uniquely.
theorem rr_exists_unique (M : F2Sat.Model) (f : Nat → Nat) (n : Nat) :
    ∃ N, F2Nam.RRUpper (F2Sat.satStr M f) n N ∧
         (∀ N', F2Nam.RRUpper (F2Sat.satStr M f) n N' → N ≤ N') ∧
         (∀ N', F2Nam.RRUpper (F2Sat.satStr M f) n N' →
            (∀ N'', F2Nam.RRUpper (F2Sat.satStr M f) n N'' → N' ≤ N'') →
            N' = N) :=
  F2Nam.RR_exists_unique (F2Sat.satStr M f) n

-- Bridge: if an AST formula p has formSize <= n and uniquely names m,
-- then m is in Nam_f(n) as enumerated by F2_Nam.namList.
theorem formSize_bounded_named (M : F2Sat.Model) (f : Nat → Nat)
    (n : Nat) (p : F2Sat.Form) (m : Nat)
    (hlen : F2Sat.formSize p ≤ n)
    (hu : F2Sat.UniqueNamesAt M f p m) :
    m ∈ F2Nam.namList (F2Sat.satStr M f) n := by
  apply F2Nam.size_bounded_named (F2Sat.satStr M f) n (F2Sat.encode p) m
  · exact hlen
  · exact (F2Sat.uniqueNamesStr_encode M f p m).2 hu

-- DEFINITION.md §2 "RR(f)(n) is the least natural number larger than every
-- (f,n)-nameable number", now checked against the EXACT |phi| <= n set.
theorem rr_exceeds_exact (M : F2Sat.Model) (f : Nat → Nat)
    (n : Nat) (phi : Formula) (m : Nat)
    (hlen : size phi ≤ n)
    (hu : F2Nam.UniqueNames (F2Sat.satStr M f) phi m) : m < rr M f n :=
  rr_upper M f n m (F2Nam.size_bounded_named (F2Sat.satStr M f) n phi m hlen hu)

-- AST form, via the encode bridge (formSize = size ∘ encode).
theorem rr_exceeds_bounded (M : F2Sat.Model) (f : Nat → Nat)
    (n : Nat) (p : F2Sat.Form) (m : Nat)
    (hlen : F2Sat.formSize p ≤ n)
    (hu : F2Sat.UniqueNamesAt M f p m) : m < rr M f n :=
  rr_upper M f n m (formSize_bounded_named M f n p m hlen hu)

end F2RR
