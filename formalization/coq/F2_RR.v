(* F2_RR.v -- Stage F2 exit (the concrete RR(f)(n) chain)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 2 ("RR(f)(n) := 1 + max Nam_f(n)",
   "Nam_f(n) is finite", "RR is the least N larger than every (f,n)-nameable
   number"); serves STATUS.md assertion #1 (semantic half in Coq route).

   This file CLOSES the Coq F2 chain by substituting the concrete
   string-level semantics `satStr M f` of F2_Oracle.v into the abstract
   `RR` of F2_Nam.v. All three ingredients now live in ONE kernel session:
     F1_EnumExact.formulas_exact (exact |phi| <= n candidate set),
     F2_Nam.namList / RR (finite name set, max + 1),
     F2_Oracle.encode / satStr / uniqueNamesStr_encode (string <-> AST).

   HONESTY BOUNDARY: (D, memR, eqR, natEmb) remains an OPAQUE PARAMETER
   BUNDLE in F2_Sat.Model; this is Tarski induction in a parameterised
   model, NOT a construction of ZFC's V. No universe axiom, no large
   cardinals, no custom axioms, no Admitted.

   Dependencies are loaded once by All.v (single topological Load chain).
   NO Admitted. *)

(* Dependencies: F1_Syntax.v -> F1_Enum.v -> F1_EnumExact.v -> F2_Nam.v ->
                F2_Sat.v -> F2_Oracle.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia.
Import ListNotations.

(* The concrete RR(f)(n) of DEFINITION.md section 2. *)
Definition RRof (M : Model) (f : nat -> nat) (n : nat) : nat :=
  RR (satStr M f) n.

Definition RRUpperOf (M : Model) (f : nat -> nat) (n N : nat) : Prop :=
  RRUpper (satStr M f) n N.

(* #1 semantic half: RR(f)(n) exists and is unique, for the CONCRETE satStr. *)
Theorem rr_exists_unique (M : Model) (f : nat -> nat) (n : nat) :
  exists N, RRUpper (satStr M f) n N /\
    (forall N', RRUpper (satStr M f) n N' -> N <= N') /\
    (forall N', RRUpper (satStr M f) n N' ->
       (forall N'', RRUpper (satStr M f) n N'' -> N' <= N'') -> N' = N).
Proof.
  exact (RR_exists_unique (satStr M f) n).
Qed.

Theorem rr_is_upper (M : Model) (f : nat -> nat) (n : nat) :
  RRUpperOf M f n (RRof M f n).
Proof.
  unfold RRUpperOf, RRof.
  exact (RR_is_upper (satStr M f) n).
Qed.

Theorem rr_minimal (M : Model) (f : nat -> nat) (n : nat) (N : nat)
  (h : RRUpperOf M f n N) : RRof M f n <= N.
Proof.
  unfold RRUpperOf, RRof.
  exact (RR_minimal (satStr M f) n N h).
Qed.

(* RR(f)(n) strictly exceeds EVERY (f,n)-nameable number. *)
Theorem rr_exceeds_exact (M : Model) (f : nat -> nat) (n : nat) :
  forall m, In m (namList (satStr M f) n) -> m < RRof M f n.
Proof.
  unfold RRof.
  exact (RR_upper (satStr M f) n).
Qed.

(* The two unique-naming predicates coincide (F2_Nam's generic one and
   F2_Oracle's string-level one are definitionally the same shape). *)
Lemma uniqueNamesStr_eq (M : Model) (f : nat -> nat)
  (phi : formula) (m : nat) :
  UniqueNamesStr M f phi m <-> UniqueNames (satStr M f) phi m.
Proof.
  unfold UniqueNamesStr, UniqueNames.
  tauto.
Qed.

(* An encoded AST of size <= n really is in the EXACT candidate set. *)
Lemma encode_in_formulasExact (p : Form) (n : nat)
  (hlen : formSize p <= n) : In (encode p) (formulas_exact n).
Proof.
  unfold formSize in hlen.
  exact ((proj2 (mem_formulas_exact n (encode p))) hlen).
Qed.

(* An AST that uniquely names m under satAt gives a string-level name. *)
Lemma namList_of_encode (M : Model) (f : nat -> nat) (n : nat)
  (p : Form) (m : nat) (hlen : formSize p <= n)
  (hu : UniqueNamesAt M f p m) : In m (namList (satStr M f) n).
Proof.
  apply (proj2 (namList_exact (satStr M f) n m)).
  exists (encode p). split.
  - unfold formSize in hlen. exact hlen.
  - apply (proj2 (uniqueNamesStr_eq M f (encode p) m)).
    apply (proj2 (uniqueNamesStr_encode M f p m)).
    exact hu.
Qed.

(* THE main theorem: every (f,n)-nameable number (in AST form) is strictly
   below RR(f)(n). This is the machine-checked counterpart of
   DEFINITION.md section 2's "1 + max Nam_f(n)" being a strict bound. *)
Theorem rr_exceeds_bounded (M : Model) (f : nat -> nat) (n : nat)
  (p : Form) (m : nat) (hlen : formSize p <= n)
  (hu : UniqueNamesAt M f p m) : m < RRof M f n.
Proof.
  unfold RRof.
  apply RR_upper.
  exact (namList_of_encode M f n p m hlen hu).
Qed.

(* RRof is exactly 1 + max of the finite name list (max empty := 0). *)
Theorem rr_eq_listMax (M : Model) (f : nat -> nat) (n : nat) :
  RRof M f n = listMax (namList (satStr M f) n) + 1.
Proof.
  unfold RRof, RR. reflexivity.
Qed.

(* The F2 exit criterion, stated in one place. *)
Theorem F2_exit (M : Model) (f : nat -> nat) (n : nat) :
  (exists N, RRUpperOf M f n N) /\
  (forall m, In m (namList (satStr M f) n) -> m < RRof M f n) /\
  (forall N, RRUpperOf M f n N -> RRof M f n <= N).
Proof.
  split.
  - exists (RRof M f n). exact (rr_is_upper M f n).
  - split.
    + exact (rr_exceeds_exact M f n).
    + exact (rr_minimal M f n).
Qed.
