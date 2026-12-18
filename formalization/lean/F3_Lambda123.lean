/- F3_Lambda123.lean -- Stage F3 (language expansion, Lambda_1--Lambda_3)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 (Lambda_2 finite symbol segment
   Sigma_2, Lambda_3 finite Henkin instances Theta) and section 3; serves
   STATUS.md assertion #9 and the syntactic half of #6/#7/#8.

   IMPORTANT LIMIT: this file formalises ONLY the LANGUAGE EXPANSION side:
   finite alphabets Sigma_1 subset Sigma_2 subset Sigma_3, explicit Goedel
   codes (injective), symbol weights, finite enumerations, and the fact that
   every size-bounded formula in the expanded alphabet is enumerated. It does
   NOT prove "language strictly expands => diagonalisation is monotone"
   (RR(R_k) > R_k), which is exactly the STATUS.md #6/#7/#8 grade-A claim.
   Hence NO assertion is upgraded. No semantics for c_i / F_i / R_i / Theta(n)
   is given (that would need a model/theory), no set theory, no axioms. -/

import F1_Syntax
import F1_Enum
import F2_Sat

namespace F3Lambda123

-- Lambda_2 alphabet: Lambda_1's Sym plus a finite initial segment
-- Sigma_2 = {c_0..c_9, F_0..F_9, R_0..R_9}. Keeping the index as Nat lets
-- the finiteness bound be checked rather than asserted.
inductive Sym2 where
  | base (s : Sym)
  | const (i : Nat)
  | fun1 (i : Nat)
  | rel1 (i : Nat)
  deriving DecidableEq, Repr

-- Lambda_3 alphabet: Lambda_2 plus unary Henkin function Theta, with
-- finitely many instances selected by a Nat code (<= 10^100 in DEFINITION.md §4;
-- here the bound is the parameter n of the enumeration).
inductive Sym3 where
  | sig2 (s : Sym2)
  | theta (n : Nat)
  deriving DecidableEq, Repr

def sym2OfSym : Sym → Sym2 := Sym2.base
def sym3OfSym2 : Sym2 → Sym3 := Sym3.sig2
def sym3OfSym : Sym → Sym3 := fun s => Sym3.sig2 (Sym2.base s)

theorem sym2OfSym_inj (a b : Sym) (h : sym2OfSym a = sym2OfSym b) : a = b := by
  simp [sym2OfSym] at h
  exact h

theorem sym3OfSym2_inj (a b : Sym2) (h : sym3OfSym2 a = sym3OfSym2 b) : a = b := by
  simp [sym3OfSym2] at h
  exact h

theorem sym3OfSym_inj (a b : Sym) (h : sym3OfSym a = sym3OfSym b) : a = b := by
  simp [sym3OfSym] at h
  exact h

-- Explicit Goedel codes, with disjoint congruence classes so injectivity
-- is a linear-arithmetic fact rather than an assumption.
def code2 : Sym2 → Nat
  | Sym2.base s => 4 * Sym.code s
  | Sym2.const i => 4 * i + 1
  | Sym2.fun1 i => 4 * i + 2
  | Sym2.rel1 i => 4 * i + 3

def code3 : Sym3 → Nat
  | Sym3.sig2 s => 2 * code2 s
  | Sym3.theta n => 2 * n + 1

theorem code2_inj (s t : Sym2) (h : code2 s = code2 t) : s = t := by
  cases s <;> cases t <;> simp [code2] at h ⊢
  all_goals try omega
  rename_i a b
  have hab : Sym.code a = Sym.code b := by omega
  exact Sym.code_inj a b hab

theorem code3_inj (s t : Sym3) (h : code3 s = code3 t) : s = t := by
  cases s <;> cases t <;> simp [code3] at h ⊢
  all_goals try omega
  rename_i a b
  have hab : code2 a = code2 b := by omega
  exact code2_inj a b hab

-- Symbol weights: index-carrying symbols cost i+1, so a length bound
-- bounds the available indices (same convention as F1_Syntax.symSize).
def symSize2 : Sym2 → Nat
  | Sym2.base s => Sym.symSize s
  | Sym2.const i => i + 1
  | Sym2.fun1 i => i + 1
  | Sym2.rel1 i => i + 1

def symSize3 : Sym3 → Nat
  | Sym3.sig2 s => symSize2 s
  | Sym3.theta n => n + 1

theorem symSize2_pos (s : Sym2) : 1 ≤ symSize2 s := by
  rcases s with ⟨a⟩ | ⟨i⟩ | ⟨i⟩ | ⟨i⟩
  · cases a <;> simp [symSize2, Sym.symSize]
  all_goals simp [symSize2]

theorem symSize3_pos (s : Sym3) : 1 ≤ symSize3 s := by
  cases s with
  | sig2 a => simpa [symSize3] using symSize2_pos a
  | theta n => simp [symSize3]

abbrev Formula2 := List Sym2
abbrev Formula3 := List Sym3

def size2 : Formula2 → Nat
  | [] => 0
  | s :: t => symSize2 s + size2 t

def size3 : Formula3 → Nat
  | [] => 0
  | s :: t => symSize3 s + size3 t

theorem length_le_size3 (phi : Formula3) : phi.length ≤ size3 phi := by
  induction phi with
  | nil => simp [size3]
  | cons s t ih =>
      simp [size3]
      have h := symSize3_pos s
      omega

-- Finite alphabet enumerations. Each is a finite List, so "finitely many
-- formulas of length <= n" survives the language expansion verbatim.
def syms2Upto (n : Nat) : List Sym2 :=
  (symsUpto n).map Sym2.base
    ++ (List.range (n + 1)).map Sym2.const
    ++ (List.range (n + 1)).map Sym2.fun1
    ++ (List.range (n + 1)).map Sym2.rel1

def syms3Upto (n : Nat) : List Sym3 :=
  (syms2Upto n).map Sym3.sig2
    ++ (List.range (n + 1)).map Sym3.theta

theorem syms2Upto_spec (n : Nat) (s : Sym2) (h : symSize2 s ≤ n) :
    s ∈ syms2Upto n := by
  cases s with
  | base a =>
      simp [syms2Upto, symsUpto_spec n a h]
  | const i =>
      simp [syms2Upto, symSize2] at h ⊢
      omega
  | fun1 i =>
      simp [syms2Upto, symSize2] at h ⊢
      omega
  | rel1 i =>
      simp [syms2Upto, symSize2] at h ⊢
      omega

theorem syms3Upto_spec (n : Nat) (s : Sym3) (h : symSize3 s ≤ n) :
    s ∈ syms3Upto n := by
  cases s with
  | sig2 a =>
      simp [syms3Upto, syms2Upto_spec n a h]
  | theta k =>
      simp [syms3Upto, symSize3] at h ⊢
      omega

-- Symbol weight is bounded by the whole formula's size.
theorem symSize3_le_size3_of_mem (phi : Formula3) (t : Sym3) (ht : t ∈ phi) :
    symSize3 t ≤ size3 phi := by
  induction phi with
  | nil => simp at ht
  | cons a u ih =>
      simp [size3] at ht ⊢
      rcases ht with rfl | hu
      · omega
      · have hh := ih hu
        omega

-- Generic word enumerator (same construction as F1Enum.words, specialised
-- by the alphabet type so it works for Sym2 / Sym3).
def words' {α : Type} (a : List α) : Nat → List (List α)
  | 0 => [[]]
  | Nat.succ k => a.flatMap fun s => (words' a k).map fun w => s :: w

theorem mem_words' {α : Type} (a : List α) (k : Nat) (phi : List α) :
    phi ∈ words' a k ↔ phi.length = k ∧ ∀ s ∈ phi, s ∈ a := by
  induction k generalizing phi with
  | zero =>
      constructor
      · intro h
        simp [words'] at h
        subst phi
        simp
      · rintro ⟨hlen, _⟩
        have heq : phi = [] := by cases phi <;> simp_all
        simp [words', heq]
  | succ k ih =>
      constructor
      · intro h
        simp [words'] at h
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
            have hlen' : t.length = k := by simp at hlen; omega
            have hw : t ∈ words' a k := (ih t).2 ⟨hlen', ht⟩
            simp [words']
            exact ⟨hs, hw⟩

def formulas3Upto (n : Nat) : List Formula3 :=
  (List.range (n + 1)).flatMap fun len => words' (syms3Upto n) len

theorem size3_mem_formulas3Upto (n : Nat) (phi : Formula3)
    (h : size3 phi ≤ n) : phi ∈ formulas3Upto n := by
  have hlen : phi.length ≤ n := Nat.le_trans (length_le_size3 phi) h
  have hall : ∀ s ∈ phi, s ∈ syms3Upto n := by
    intro s hs
    apply syms3Upto_spec
    have hle := symSize3_le_size3_of_mem phi s hs
    omega
  have hw : phi ∈ words' (syms3Upto n) phi.length :=
    (mem_words' (syms3Upto n) phi.length phi).2 ⟨rfl, hall⟩
  unfold formulas3Upto
  simp only [List.mem_flatMap, List.mem_range]
  exact ⟨phi.length, by omega, hw⟩

-- Lambda_1 subset Lambda_2 subset Lambda_3, at the level of encoded
-- symbol strings. map over an injective function preserves distinctness.
def liftTo3 (phi : Formula) : Formula3 := phi.map sym3OfSym

theorem liftTo3_inj (p q : Formula) (h : liftTo3 p = liftTo3 q) : p = q := by
  unfold liftTo3 at h
  induction p generalizing q with
  | nil =>
      cases q <;> simp_all [sym3OfSym]
  | cons a t ih =>
      cases q with
      | nil => simp [sym3OfSym] at h
      | cons b u =>
          simp [sym3OfSym] at h
          rcases h with ⟨hab, htu⟩
          subst b
          exact congrArg (fun x => a :: x) (ih u htu)

-- The Tarski semantics of F2_Sat is determined by decodeForm, a FUNCTION.
-- Enlarging the alphabet therefore cannot make a well-formed string have
-- two parsed ASTs. This is the only "monotonicity-like" fact claimed here;
-- it is about UNIQUENESS OF PARSING, not about growth of RR.
theorem decodeForm_is_function (phi : Formula) (p q : F2Sat.Form)
    (hp : F2Sat.decodeForm phi = some p) (hq : F2Sat.decodeForm phi = some q) :
    p = q := by
  rw [hp] at hq
  exact Option.some.inj hq

end F3Lambda123
