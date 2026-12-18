/- F1_Syntax.lean -- Stage F1 (encoding layer) for Laevatain's Number
   Corresponds to DEFINITION.md section 1 (meta-theoretic convention)
   and section 2 (oracle micro-language); serves STATUS.md assertion #1
   at the encoding layer only.
   NO Sat, NO oracle semantics, NO set theory, NO axioms, NO large cardinals.
   Exit criterion of F1: decidable computation of length(phi) <= n.
   Completeness of formulasUpto is deferred to F1_Enum.lean. -/

inductive Sym where
  | mem | eq | not | and | ex | lp | rp | comma | oracle
  | var (i : Nat)
  deriving DecidableEq, Repr

namespace Sym

def code : Sym → Nat
  | mem => 0 | eq => 1 | not => 2 | and => 3 | ex => 4
  | lp => 5 | rp => 6 | comma => 7 | oracle => 8
  | var i => 9 + 2 * i

theorem code_inj (s t : Sym) (h : code s = code t) : s = t := by
  cases s <;> cases t <;> simp [code] at h ⊢ <;> omega

-- Symbol weight: x_i costs i+1, so a length bound bounds the index set.
-- This makes "finitely many formulas of length <= n" true.
def symSize : Sym → Nat
  | var i => i + 1
  | _ => 1

end Sym

abbrev Formula := List Sym

def size : Formula → Nat
  | [] => 0
  | s :: t => Sym.symSize s + size t

theorem size_var_bound (i n : Nat) (h : size [Sym.var i] ≤ n) : i < n := by
  simp [size, Sym.symSize] at h
  omega

def lengthOk (n : Nat) (phi : Formula) : Bool := decide (size phi ≤ n)

theorem lengthOk_spec (n : Nat) (phi : Formula) :
    lengthOk n phi = true ↔ size phi ≤ n := by
  simp [lengthOk]

example : lengthOk 3 [Sym.mem, Sym.var 2] = false := by native_decide

-- Finite symbol enumeration for the F2 finiteness lemma.
def varSyms : Nat → List Sym
  | 0 => []
  | Nat.succ k => varSyms k ++ [Sym.var k]

theorem in_varSyms (n i : Nat) : Sym.var i ∈ varSyms n ↔ i < n := by
  induction n with
  | zero => simp [varSyms]
  | succ k ih =>
      simp [varSyms, ih]
      omega

def fixedSyms : List Sym :=
  [Sym.mem, Sym.eq, Sym.not, Sym.and, Sym.ex, Sym.lp, Sym.rp, Sym.comma, Sym.oracle]

def symsUpto : Nat → List Sym
  | 0 => []
  | Nat.succ k => fixedSyms ++ varSyms (Nat.succ k)

theorem symsUpto_spec (n : Nat) (s : Sym) (h : Sym.symSize s ≤ n) : s ∈ symsUpto n := by
  cases n with
  | zero =>
      cases s <;> simp [Sym.symSize] at h
  | succ k =>
      cases s <;> simp [symsUpto, fixedSyms, Sym.symSize] at h ⊢
      · rw [in_varSyms]
        omega

-- Enumerate all words over a finite alphabet, then all length-bounded formulas.
-- Completeness proof (words_spec / formulasUpto_spec) is F1_Enum.lean.
def words (a : List Sym) : Nat → List Formula
  | 0 => [[]]
  | Nat.succ k => a.flatMap fun s => (words a k).map fun w => s :: w

def formulasUpto (n : Nat) : List Formula :=
  (List.range (n + 1)).flatMap fun len => words (symsUpto n) len
