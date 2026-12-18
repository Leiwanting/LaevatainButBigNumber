(* F3_Hierarchy.v -- Stage F3 (finite hierarchy, Lambda_1)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 3 (finite Rayo hierarchy,
   L = R_10(10^100)) and serves STATUS.md assertions #2, #3, #9.

   Parallel to lean/F3_Hierarchy.lean, but on the Coq route: the concrete
   string-level RRof of F2_RR.v (which itself came from F2_Nam.RR +
   F2_Oracle.satStr) is iterated by STRUCTURAL RECURSION on k. Coq's
   termination checker guarantees no cycle, no limit-ordinal rule, and
   that each step depends only on the previously defined function.

   HONESTY BOUNDARY: this is a 10-step finite recursion on Nat, NOT an
   ordinal-indexed hierarchy, NOT the A-grade monotonicity claim
   "R_{k+1} > R_k". No set-theory construction of V, no GU / large
   cardinal axiom, no Admitted. STATUS.md's 15 assertion grades are
   unchanged.

   Dependencies are loaded once by All.v (single topological Load chain).
   NO Admitted. *)

(* Dependencies: F1_Syntax.v -> ... -> F2_RR.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia.
Import ListNotations.

(* RRf M f : the RR operator through the concrete string semantics whose
   oracle is the graph of f. This is exactly F2_RR.RRof, renamed to align
   with DEFINITION.md section 3's notation. *)
Definition RRf (M : Model) (f : nat -> nat) : nat -> nat :=
  RRof M f.

(* R_0 := id_N, R_{k+1} := RR(R_k). Structural recursion on k. *)
Fixpoint Rk (M : Model) (k : nat) : nat -> nat :=
  match k with
  | 0 => fun n => n
  | S k' => RRf M (Rk M k')
  end.

Lemma Rk_zero (M : Model) : Rk M 0 = fun n => n.
Proof. reflexivity. Qed.

Lemma Rk_succ (M : Model) (k : nat) :
  Rk M (k + 1) = RRf M (Rk M k).
Proof.
  replace (k + 1) with (S k) by lia.
  reflexivity.
Qed.

(* #2: each finite layer is a total function, hence well-defined. *)
Lemma Rk_is_fun (M : Model) (k : nat) :
  exists g : nat -> nat, g = Rk M k.
Proof. exists (Rk M k); reflexivity. Qed.

(* The RR step is the strict upper bound of the (f,n)-nameable numbers,
   by F2_RR.rr_exceeds_exact specialised to f = Rk M k. *)
Lemma RRf_step_upper (M : Model) (k : nat) (n : nat) :
  forall m, In m (namList (satStr M (Rk M k)) n) ->
    m < Rk M (k + 1) n.
Proof.
  intros m hm.
  replace (k + 1) with (S k) by lia.
  cbn [Rk].
  unfold RRf.
  exact (rr_exceeds_exact M (Rk M k) n m hm).
Qed.

(* #3: L is a definite natural number. The value is NOT computed:
   RR is noncomputable in spirit (namList uses classical choice via
   constructive_indefinite_description), but here it is a closed Coq term. *)
Definition L (M : Model) : nat := Rk M 10 (10 ^ 100).

Lemma L_is_nat (M : Model) :
  exists v : nat, v = L M /\ (forall w : nat, w = L M -> w = v).
Proof.
  exists (L M). split.
  - reflexivity.
  - intros w hw. exact hw.
Qed.

Lemma L_eq (M : Model) :
  L M = RRf M (Rk M 9) (10 ^ 100).
Proof.
  unfold L.
  replace 10 with (9 + 1) by lia.
  rewrite Rk_succ.
  reflexivity.
Qed.

(* Expanded form of DEFINITION.md section 3: exactly ten RR applications. *)
Lemma L_expanded (M : Model) :
  L M =
    RRf M (RRf M (RRf M (RRf M (RRf M (RRf M (RRf M (RRf M
      (RRf M (RRf M (fun n => n)))))))))) (10 ^ 100).
Proof.
  reflexivity.
Qed.

(* The recursion really is finite: no layer beyond 10 is used by L, and
   Rk is a structural recursion (no transfinite/ordinal rule). *)
Lemma L_uses_ten_steps (M : Model) : L M = Rk M 10 (10 ^ 100).
Proof. reflexivity. Qed.

(* Each of the 10 steps is the concrete RRof, i.e. 1 + max Nam, so the
   whole chain is anchored in the FINITE exact candidate set of F1. *)
Lemma RRf_eq_RRof (M : Model) (f : nat -> nat) (n : nat) :
  RRf M f n = RRof M f n.
Proof. reflexivity. Qed.

Lemma RRf_eq_listMax (M : Model) (f : nat -> nat) (n : nat) :
  RRf M f n = listMax (namList (satStr M f) n) + 1.
Proof.
  unfold RRf.
  exact (rr_eq_listMax M f n).
Qed.

