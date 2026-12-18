(* F1_Assign.v -- Stage F1 (variable assignment / index bound)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 1 (variables x_i are ONE symbol,
   but their Goedel code and weight depend on i) and section 2;
   serves STATUS.md assertion #1 (finiteness of bounded formulas).
   NO Sat, NO oracle semantics, NO set theory, NO axioms.

   Dependency: F1_Syntax.v, loaded once by All.v (single topological Load chain). *)

(* Dependencies: F1_Syntax.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.PeanoNat Coq.micromega.Lia.
Import ListNotations.

(* The variable indices occurring in a formula. *)
Fixpoint vars_of (phi : formula) : list nat :=
  match phi with
  | [] => []
  | Svar i :: t => i :: vars_of t
  | _ :: t => vars_of t
  end.

Lemma mem_vars_of : forall (phi : formula) (i : nat),
  In i (vars_of phi) <-> In (Svar i) phi.
Proof.
  induction phi as [|s t IH]; intro i; simpl.
  - tauto.
  - destruct s; simpl; rewrite (IH i).
    all: try solve [ split; [ intro H; right; exact H |
      intros [Hbad | H]; [ discriminate Hbad | exact H ] ] ].
    (* Only the Svar case remains; tauto cannot handle constructor injection. *)
    split.
    + intros [Hij | Ht].
      * left; subst; reflexivity.
      * right; exact Ht.
    + intros [Heq | Ht].
      * left; congruence.
      * right; exact Ht.
Qed.

(* Symbol weight is bounded by the whole formula's size. *)
Lemma sym_size_le_size_of_mem : forall (phi : formula) (s : Sym),
  In s phi -> sym_size s <= size phi.
Proof.
  induction phi as [|a t IH]; intros s Hs.
  - simpl in Hs; contradiction.
  - simpl in Hs. destruct Hs as [Heq | Hrest].
    + subst s. simpl. lia.
    + specialize (IH s Hrest). simpl. lia.
Qed.

(* Under a length bound, every occurring variable index is bounded by n.
   This is why only finitely many variable symbols are available. *)
Lemma var_bound_of_size : forall (phi : formula) (n : nat),
  size phi <= n -> forall i, In i (vars_of phi) -> i < n.
Proof.
  intros phi n Hn i Hi.
  rewrite mem_vars_of in Hi.
  pose proof (sym_size_le_size_of_mem phi (Svar i) Hi) as Hsym.
  simpl in Hsym.
  lia.
Qed.

(* The Goedel code grows with the index, so bounded indices give a
   bounded code segment (used by the finite alphabet enumeration). *)
Lemma code_var_bound : forall n i, sym_size (Svar i) <= n ->
  code (Svar i) <= 9 + 2 * n.
Proof.
  intros n i H. simpl in H. simpl. lia.
Qed.
