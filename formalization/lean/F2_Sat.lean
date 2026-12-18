/- F2_Sat.lean -- Stage F2 (Tarski satisfaction, parameterised model)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 1 (Tarski induction, "forall R over
   V") and section 2 (the O_f clause of Sat_f); serves STATUS.md assertion
   #1 (semantic half) and #9.
   NO set-theory construction of V, NO axioms, NO large cardinals.

   The Tarski "forall R" quantification over all of V is rendered as a
   syntactic clause predicate SatClause M f R plus the uniqueness theorem
   sat_unique: any R satisfying the clauses coincides with sat. This is the
   structural (language-side) content of DEFINITION.md section 1; the
   ambient ZFC universe is kept as an opaque Model parameter (D, mem, eq,
   natEmb), NOT constructed. -/

import F1_Syntax
import F2_Nam

namespace F2Sat

-- Syntax tree of the oracle micro-language mu_f.
-- Index 0 plays the role of x_1 (the unique free variable of Form_1).
inductive Form where
  | mem (i j : Nat)
  | eq (i j : Nat)
  | not (p : Form)
  | and (p q : Form)
  | ex (i : Nat) (p : Form)
  | oracle (i j : Nat)
  deriving DecidableEq, Repr

-- Opaque ambient model: D is the domain (in the intended reading, V),
-- mem/eq are its relations, natEmb embeds the natural numbers.
structure Model where
  D : Type
  mem : D → D → Prop
  eq : D → D → Prop
  natEmb : Nat → D

abbrev assign (M : Model) := Nat → M.D

def upd (M : Model) (s : assign M) (i : Nat) (x : M.D) : assign M :=
  fun j => if j = i then x else s j

-- Tarski satisfaction by structural recursion on the formula.
def sat (M : Model) (f : Nat → Nat) : Form → assign M → Prop
  | Form.mem i j, s => M.mem (s i) (s j)
  | Form.eq i j, s => M.eq (s i) (s j)
  | Form.not p, s => ¬ sat M f p s
  | Form.and p q, s => sat M f p s ∧ sat M f q s
  | Form.ex i p, s => ∃ x : M.D, sat M f p (upd M s i x)
  -- O_f(x_i,x_j) iff s(x_i),s(x_j) are naturals and f(s(x_i)) = s(x_j)
  | Form.oracle i j, s =>
      ∃ a b : Nat, s i = M.natEmb a ∧ s j = M.natEmb b ∧ f a = b

-- The six inductive conditions of the "forall R" clause in DEFINITION.md §1.
def SatClause (M : Model) (f : Nat → Nat)
    (R : Form → assign M → Prop) : Prop :=
  (∀ i j s, R (Form.mem i j) s ↔ M.mem (s i) (s j)) ∧
  (∀ i j s, R (Form.eq i j) s ↔ M.eq (s i) (s j)) ∧
  (∀ p s, R (Form.not p) s ↔ ¬ R p s) ∧
  (∀ p q s, R (Form.and p q) s ↔ R p s ∧ R q s) ∧
  (∀ i p s, R (Form.ex i p) s ↔ ∃ x, R p (upd M s i x)) ∧
  (∀ i j s, R (Form.oracle i j) s ↔
      ∃ a b : Nat, s i = M.natEmb a ∧ s j = M.natEmb b ∧ f a = b)

theorem sat_clause (M : Model) (f : Nat → Nat) : SatClause M f (sat M f) := by
  unfold SatClause
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

-- Tarski induction: the satisfaction relation is the UNIQUE relation
-- meeting the clauses. This is the machine-checked form of
-- "forall R { (R meets the clauses) => R([phi], s) }" in DEFINITION.md §1.
theorem sat_unique (M : Model) (f : Nat → Nat)
    (R : Form → assign M → Prop) (hR : SatClause M f R) :
    ∀ p s, R p s ↔ sat M f p s := by
  intro p
  induction p with
  | mem i j => intro s; exact (hR.1 i j s).trans (by rfl)
  | eq i j => intro s; exact (hR.2.1 i j s).trans (by rfl)
  | not q ih => intro s; exact (hR.2.2.1 q s).trans (not_congr (ih s))
  | and q r ihq ihr =>
      intro s
      exact (hR.2.2.2.1 q r s).trans (and_congr (ihq s) (ihr s))
  | ex i q ih =>
      intro s
      exact (hR.2.2.2.2.1 i q s).trans
        (exists_congr (fun x => ih (upd M s i x)))
  | oracle i j => intro s; exact (hR.2.2.2.2.2 i j s).trans (by rfl)

-- Assignment with x_1 (index 0) <- m, all other variables <- 0.
def assignOf (M : Model) (m : Nat) : assign M :=
  fun i => if i = 0 then M.natEmb m else M.natEmb 0

def satAt (M : Model) (f : Nat → Nat) (p : Form) (m : Nat) : Prop :=
  sat M f p (assignOf M m)

-- "p uniquely names m" at the level of the concrete semantics.
def UniqueNamesAt (M : Model) (f : Nat → Nat) (p : Form) (m : Nat) : Prop :=
  satAt M f p m ∧ ∀ m', satAt M f p m' → m' = m

/- Bridge between the AST and the symbol-string counting of F1.
   encode prints a fully parenthesised prefix form over Sym; decode is the
   inverse (returning the unconsumed tail). The pair of theorems below is
   the machine-checked counterpart of "explicit Goedel correspondence". -/
def encode : Form → Formula
  | Form.mem i j => [Sym.lp, Sym.mem, Sym.var i, Sym.var j, Sym.rp]
  | Form.eq i j => [Sym.lp, Sym.eq, Sym.var i, Sym.var j, Sym.rp]
  | Form.oracle i j => [Sym.lp, Sym.oracle, Sym.var i, Sym.var j, Sym.rp]
  | Form.not p => [Sym.lp, Sym.not] ++ encode p ++ [Sym.rp]
  | Form.and p q => [Sym.lp, Sym.and] ++ encode p ++ encode q ++ [Sym.rp]
  | Form.ex i p => [Sym.lp, Sym.ex, Sym.var i] ++ encode p ++ [Sym.rp]

-- decodeFuel is a structural recursion on a Nat "fuel", so Lean generates
-- ordinary equational lemmas (no well-founded recursion complications).
def decodeFuel : Nat → Formula → Option (Form × Formula)
  | 0, _ => none
  | Nat.succ _, Sym.lp :: Sym.mem :: Sym.var i :: Sym.var j :: Sym.rp :: t =>
      some (Form.mem i j, t)
  | Nat.succ _, Sym.lp :: Sym.eq :: Sym.var i :: Sym.var j :: Sym.rp :: t =>
      some (Form.eq i j, t)
  | Nat.succ _, Sym.lp :: Sym.oracle :: Sym.var i :: Sym.var j :: Sym.rp :: t =>
      some (Form.oracle i j, t)
  | Nat.succ k, Sym.lp :: Sym.not :: t =>
      match decodeFuel k t with
      | some (p, Sym.rp :: t') => some (Form.not p, t')
      | _ => none
  | Nat.succ k, Sym.lp :: Sym.and :: t =>
      match decodeFuel k t with
      | some (p, u) =>
          match decodeFuel k u with
          | some (q, Sym.rp :: t') => some (Form.and p q, t')
          | _ => none
      | _ => none
  | Nat.succ k, Sym.lp :: Sym.ex :: Sym.var i :: t =>
      match decodeFuel k t with
      | some (p, Sym.rp :: t') => some (Form.ex i p, t')
      | _ => none
  | Nat.succ _, _ => none

def decode (phi : Formula) : Option (Form × Formula) :=
  decodeFuel (phi.length + 1) phi

theorem decodeFuel_encode_append (p : Form) (t : Formula) (k : Nat)
    (hk : (encode p).length + 1 ≤ k) :
    decodeFuel k (encode p ++ t) = some (p, t) := by
  induction p generalizing t k with
  | mem i j =>
      cases k with
      | zero => omega
      | succ k => simp [encode, decodeFuel]
  | eq i j =>
      cases k with
      | zero => omega
      | succ k => simp [encode, decodeFuel]
  | oracle i j =>
      cases k with
      | zero => omega
      | succ k => simp [encode, decodeFuel]
  | not q ih =>
      cases k with
      | zero => omega
      | succ k =>
          have hk' : (encode q).length + 1 ≤ k := by
            simp [encode] at hk ⊢
            omega
          have hp := ih ([Sym.rp] ++ t) k hk'
          simp [encode, decodeFuel]
          rw [show decodeFuel k (encode q ++ Sym.rp :: t) = some (q, Sym.rp :: t) by
                simpa [List.append_assoc] using hp]
  | and q r ihq ihr =>
      cases k with
      | zero => omega
      | succ k =>
          have hkq : (encode q).length + 1 ≤ k := by
            simp [encode] at hk ⊢
            omega
          have hkr : (encode r).length + 1 ≤ k := by
            simp [encode] at hk ⊢
            omega
          have hp := ihq (encode r ++ [Sym.rp] ++ t) k hkq
          have hq := ihr ([Sym.rp] ++ t) k hkr
          have hp' : decodeFuel k (encode q ++ (encode r ++ Sym.rp :: t)) =
                       some (q, encode r ++ Sym.rp :: t) := by
            simpa [List.append_assoc] using hp
          have hq' : decodeFuel k (encode r ++ Sym.rp :: t) =
                       some (r, Sym.rp :: t) := by
            simpa [List.append_assoc] using hq
          simp [encode, decodeFuel, hp', hq']
  | ex i q ih =>
      cases k with
      | zero => omega
      | succ k =>
          have hk' : (encode q).length + 1 ≤ k := by
            simp [encode] at hk ⊢
            omega
          have hp := ih ([Sym.rp] ++ t) k hk'
          simp [encode, decodeFuel]
          rw [show decodeFuel k (encode q ++ Sym.rp :: t) = some (q, Sym.rp :: t) by
                simpa [List.append_assoc] using hp]

theorem decode_encode_append (p : Form) (t : Formula) :
    decode (encode p ++ t) = some (p, t) := by
  unfold decode
  apply decodeFuel_encode_append
  simp

theorem decode_encode (p : Form) : decode (encode p) = some (p, []) := by
  simpa using decode_encode_append p []

theorem encode_inj (p q : Form) (h : encode p = encode q) : p = q := by
  have hp := decode_encode p
  have hq := decode_encode q
  rw [h] at hp
  have : some (p, []) = some (q, []) := hp.symm.trans hq
  exact congrArg Prod.fst (Option.some.inj this)

def decodeForm (phi : Formula) : Option Form :=
  match decode phi with
  | some (p, []) => some p
  | _ => none

theorem decodeForm_encode (p : Form) : decodeForm (encode p) = some p := by
  simp [decodeForm, decode_encode]

-- Formula length in the sense of DEFINITION.md §1 (symbol-string count).
def formSize (p : Form) : Nat := size (encode p)

-- Symbol-string semantics: the AST is recovered by decodeForm (a function,
-- hence uniqueness of the parsed formula is automatic).
def satStr (M : Model) (f : Nat → Nat) (phi : Formula) (m : Nat) : Prop :=
  match decodeForm phi with
  | some p => satAt M f p m
  | none => False

theorem satStr_encode (M : Model) (f : Nat → Nat) (p : Form) (m : Nat) :
    satStr M f (encode p) m ↔ satAt M f p m := by
  simp [satStr, decodeForm_encode]

theorem uniqueNamesStr_encode (M : Model) (f : Nat → Nat) (p : Form) (m : Nat) :
    F2Nam.UniqueNames (satStr M f) (encode p) m ↔ UniqueNamesAt M f p m := by
  unfold F2Nam.UniqueNames UniqueNamesAt
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(satStr_encode M f p m).1 h1, ?_⟩
    intro m' hm'
    exact h2 m' ((satStr_encode M f p m').2 hm')
  · rintro ⟨h1, h2⟩
    refine ⟨(satStr_encode M f p m).2 h1, ?_⟩
    intro m' hm'
    exact h2 m' ((satStr_encode M f p m').1 hm')

end F2Sat
