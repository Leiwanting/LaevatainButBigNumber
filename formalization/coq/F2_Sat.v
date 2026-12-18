(* F2_Sat.v -- Stage F2 (parameterised model + Tarski clauses)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 1 (Sat, forall R over V) and
   section 2 (oracle micro-language); serves STATUS.md assertion #1.

   HONESTY BOUNDARY: (D, memR, eqR, natEmb) is an OPAQUE PARAMETER BUNDLE.
   This is the syntactic / structural version of Tarski induction, NOT a
   construction of the real ZFC universe V. The O_f clause is expressed
   using natEmb only; no set theory, no Grothendieck universe, no axioms.

   The string-level bridge (encode / decode / satStr) and the O_f
   definability details belong to F2_Oracle.v.
   Dependencies are loaded once by All.v (single topological Load chain).
   NO Admitted. *)

(* Dependencies: F1_Syntax.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia Coq.Logic.Classical.
Import ListNotations.

(* Formula AST: Tarski recursion is on STRUCTURE, while F1_Syntax.formula
   is a symbol string used only for length counting. *)
Inductive Form : Set :=
| Fmem (i j : nat)
| Feq (i j : nat)
| Fnot (p : Form)
| Fand (p q : Form)
| Fex (i : nat) (p : Form)
| Foracle (i j : nat).

Record Model : Type := {
  D : Type;
  memR : D -> D -> Prop;
  eqR : D -> D -> Prop;
  natEmb : nat -> D
}.

Definition assign (M : Model) := nat -> D M.

Definition upd (M : Model) (s : assign M) (i : nat) (x : D M) : assign M :=
  fun j => if Nat.eq_dec j i then x else s j.

Lemma upd_eq (M : Model) (s : assign M) (i : nat) (x : D M) :
  upd M s i x i = x.
Proof.
  unfold upd. destruct (Nat.eq_dec i i) as [h | h].
  - reflexivity.
  - contradiction.
Qed.

(* The six Tarski recursion clauses. f : nat -> nat is the oracle graph. *)
Fixpoint sat (M : Model) (f : nat -> nat) (p : Form) (s : assign M) : Prop :=
  match p with
  | Fmem i j => memR M (s i) (s j)
  | Feq i j => eqR M (s i) (s j)
  | Fnot p => ~ sat M f p s
  | Fand p q => sat M f p s /\ sat M f q s
  | Fex i p => exists x : D M, sat M f p (upd M s i x)
  | Foracle i j =>
      exists a b, s i = natEmb M a /\ s j = natEmb M b /\ f a = b
  end.

(* Syntactic stand-in for "forall R { ... => R(code(phi), s) }":
   any R satisfying the same clauses coincides with sat. *)
Definition SatClause (M : Model) (f : nat -> nat)
  (R : Form -> assign M -> Prop) : Prop :=
  (forall i j s, R (Fmem i j) s <-> memR M (s i) (s j)) /\
  (forall i j s, R (Feq i j) s <-> eqR M (s i) (s j)) /\
  (forall p s, R (Fnot p) s <-> ~ R p s) /\
  (forall p q s, R (Fand p q) s <-> R p s /\ R q s) /\
  (forall i p s, R (Fex i p) s <-> exists x : D M, R p (upd M s i x)) /\
  (forall i j s, R (Foracle i j) s <->
      exists a b, s i = natEmb M a /\ s j = natEmb M b /\ f a = b).

Lemma sat_clause (M : Model) (f : nat -> nat) : SatClause M f (sat M f).
Proof.
  unfold SatClause. repeat split; intros; simpl in *; tauto.
Qed.

(* Tarski induction, structural version: the clause system has a UNIQUE
   solution. This is the machine-checked counterpart of DEFINITION.md
   section 1's forall R formulation (parameterised-model version). *)
Lemma sat_unique (M : Model) (f : nat -> nat)
  (R : Form -> assign M -> Prop) (h : SatClause M f R) :
  forall p s, R p s <-> sat M f p s.
Proof.
  destruct h as [h1 [h2 [h3 [h4 [h5 h6]]]]].
  induction p as [i j | i j | p IH | p IHp q IHq | i p IH | i j]; intro s; simpl.
  - exact (h1 i j s).
  - exact (h2 i j s).
  - split.
    + intro H.
      pose proof (proj1 (h3 p s) H) as Hnr.
      intro Hsat.
      apply Hnr.
      apply (proj2 (IH s)).
      exact Hsat.
    + intro Hnsat.
      apply (proj2 (h3 p s)).
      intro Hr.
      apply Hnsat.
      apply (proj1 (IH s)).
      exact Hr.
  - split.
    + intro H.
      pose proof (proj1 (h4 p q s) H) as Hpq.
      split.
      * apply (proj1 (IHp s)). exact (proj1 Hpq).
      * apply (proj1 (IHq s)). exact (proj2 Hpq).
    + intro H.
      apply (proj2 (h4 p q s)).
      split.
      * apply (proj2 (IHp s)). exact (proj1 H).
      * apply (proj2 (IHq s)). exact (proj2 H).
  - split.
    + intro H.
      destruct (proj1 (h5 i p s) H) as [x Hx].
      exists x.
      apply (proj1 (IH (upd M s i x))).
      exact Hx.
    + intro H.
      apply (proj2 (h5 i p s)).
      destruct H as [x Hx].
      exists x.
      apply (proj2 (IH (upd M s i x))).
      exact Hx.
  - exact (h6 i j s).
Qed.

(* Assignment specialised to numbering m, and the name predicate. *)
Definition assignOf (M : Model) (m : nat) : assign M :=
  fun _ => natEmb M m.

Definition satAt (M : Model) (f : nat -> nat) (p : Form) (m : nat) : Prop :=
  sat M f p (assignOf M m).

Definition UniqueNamesAt (M : Model) (f : nat -> nat) (p : Form) (m : nat)
  : Prop :=
  satAt M f p m /\ forall m', satAt M f p m' -> m' = m.

(* The oracle clause is a genuine field of the clause system, not an axiom:
   Foracle is one of the six constructors and h6 is one of the six clauses. *)
Lemma oracle_clause_is_clause (M : Model) (f : nat -> nat)
  (R : Form -> assign M -> Prop) (h : SatClause M f R) :
  forall i j s, R (Foracle i j) s <->
    exists a b, s i = natEmb M a /\ s j = natEmb M b /\ f a = b.
Proof.
  destruct h as [h1 [h2 [h3 [h4 [h5 h6]]]]].
  exact h6.
Qed.
