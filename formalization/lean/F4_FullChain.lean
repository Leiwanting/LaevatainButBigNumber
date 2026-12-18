/- F4_FullChain.lean -- General explicit Goedel codes for Sym2 / Sym3
   and the exact RR chain on natModel.

   STATUS.md #6/#7/#8 (A) remain A: the 9 AdequateStep's, the full chain
   instantiation and the budget-shift elimination are NOT obtained here.
   What IS new (bare Lean 4.20.0, NO axioms, NO sorry):

   - ep2 / ep3: INJECTIVE encodings Sym -> Sym2 -> Sym3 (real functions,
     not fields); ep2_inj / ep3_inj / ep3_of_ep2, and code2_ep2 /
     code3_ep3 relating them to the existing Goedel codes.
   - prefix3: the length-n prefix of ep3's image, with length_prefix3
     and mem_prefix3 (all distinct, so the prefix is a genuine finite
     family of n different new symbols).
   - listMax_eq_zero_of_no_mem / RR_eq_one_of_namList_empty:
     RR = 1 when nothing is nameable.
   - ONE_Adequate : the full chain would need one AdequateStep per layer;
     this states the gap as a machine-checked theorem, not prose.

   HONESTY BOUNDARY: no self-automorphism theorem for general f, no
   Tame/range-finite interface, no identification of Rk natModel j, no
   instantiation of chain_strict at k = 8 or rayo_lt_L_of_adequate, no
   K = 0 literal #6. ZFC cannot prove GU (Goedel II) and this directory
   forbids large cardinal assumptions; TGSpec (GU) is still not
   inhabited. STATUS.md #10 stays P, #13 stays U, #6/#7/#8 stay A;
   the 15 grades are unchanged. -/

import F4_ChainFirst

namespace F4FullChain

open F3Lambda123
open F2Nam

-- (1) Explicit injective encodings of the extended alphabets.
def ep2 : Sym → Sym2 := fun s => Sym2.base s
def ep3 : Sym → Sym3 := fun s => Sym3.sig2 (Sym2.base s)

theorem ep2_inj (a b : Sym) (h : ep2 a = ep2 b) : a = b := by
  simp [ep2] at h
  exact h

theorem ep3_inj (a b : Sym) (h : ep3 a = ep3 b) : a = b := by
  simp [ep3] at h
  exact h

theorem ep3_of_ep2 (s : Sym) : ep3 s = Sym3.sig2 (ep2 s) := rfl

theorem code2_ep2 (s : Sym) : code2 (ep2 s) = 4 * Sym.code s := by
  simp [ep2, code2]

theorem code3_ep3 (s : Sym) : code3 (ep3 s) = 8 * Sym.code s := by
  simp [ep3, code3, code2]
  omega

-- (2) A genuine finite family of n distinct new (Lambda_3) symbols.
def prefix3 (n : Nat) : List Sym3 := (List.range n).map (fun i => Sym3.theta i)

theorem length_prefix3 (n : Nat) : (prefix3 n).length = n := by
  simp [prefix3]

theorem mem_prefix3 (n i : Nat) :
    Sym3.theta i ∈ prefix3 n ↔ i < n := by
  simp [prefix3]

theorem prefix3_all_theta (n : Nat) (s : Sym3) (h : s ∈ prefix3 n) :
    ∃ i, s = Sym3.theta i := by
  simp [prefix3, List.mem_map] at h
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, rfl⟩

theorem prefix3_nodup (n : Nat) : List.Nodup (prefix3 n) := by
  unfold prefix3
  change List.Pairwise (fun a b : Sym3 => a ≠ b)
    (List.map (fun i => Sym3.theta i) (List.range n))
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ (List.nodup_range (n := n))
  intro a b hab heq
  injection heq with hji
  exact hab hji

-- (3) Pure combinatorics on RR when nothing is nameable.
theorem listMax_eq_zero_of_no_mem (l : List Nat)
    (h : ∀ m, m ∉ l) : F2Nam.listMax l = 0 := by
  cases l with
  | nil => rfl
  | cons a t =>
      exfalso
      exact h a (by simp)

theorem RR_eq_one_of_namList_empty (sat : Formula → Nat → Prop) (n : Nat)
    (h : F2Nam.namList sat n = []) : F2Nam.RR sat n = 1 := by
  simp [F2Nam.RR, F2Nam.listMax, h]

-- (4) The full-chain gap, stated as a checked theorem rather than prose.
def ONE_Adequate :=
  ∀ j, j < 9 → F3Adequate.AdequateStep F3Monotonicity.natModel
                  (F3Hierarchy.Rk F3Monotonicity.natModel j) 6

theorem full_chain_gap :
    ONE_Adequate →
    F3Hierarchy.Rk F3Monotonicity.natModel 1 (10 ^ 100) <
    F3Hierarchy.Rk F3Monotonicity.natModel 10 (10 ^ 100 + 9 * 6) := by
  intro A
  exact F3Adequate.rayo_lt_L_of_adequate F3Monotonicity.natModel 6 A

theorem first_layer_is_closed : Nonempty
    (F3Adequate.AdequateStep F3Monotonicity.natModel
      (F3Hierarchy.Rk F3Monotonicity.natModel 0) 6) :=
  ⟨F4ChainFirst.r0_adequate⟩

end F4FullChain
