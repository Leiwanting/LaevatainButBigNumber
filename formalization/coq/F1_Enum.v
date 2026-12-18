(* F1_Enum.v -- Stage F1 (enumeration completeness)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 1 (symbol counting) and section 2
   ("only finitely many formulas of length <= n"); serves STATUS.md
   assertion #1 and the F1 exit criterion.
   NO Sat, NO oracle semantics, NO set theory, NO axioms. *)

(* Dependencies: F1_Syntax.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat Coq.micromega.Lia.
Import ListNotations.

Lemma sym_size_pos : forall s : Sym, 1 <= sym_size s.
Proof. destruct s; simpl; lia. Qed.

Lemma length_le_size : forall phi : formula, length phi <= size phi.
Proof.
  induction phi as [|s t IH]; simpl.
  - lia.
  - pose proof (sym_size_pos s). lia.
Qed.

(* words a k enumerates exactly the length-k words over alphabet a. *)
Lemma mem_words : forall (a : list Sym) (k : nat) (phi : formula),
  In phi (words a k) <-> length phi = k /\ (forall s, In s phi -> In s a).
Proof.
  induction k as [|k IH]; intros phi; split.
  - intro H. simpl in H. destruct H as [Heq | Hbad].
    + subst phi. simpl. split; [reflexivity | intros s Hs; simpl in Hs; contradiction].
    + contradiction.
  - intros [Hlen _]. destruct phi as [|s t].
    + simpl. left; reflexivity.
    + simpl in Hlen. lia.
  - intro H. simpl in H.
    apply in_flat_map in H. destruct H as [s [Hs Hw]].
    apply in_map_iff in Hw. destruct Hw as [w [Hweq Hwk]].
    apply IH in Hwk. destruct Hwk as [Hlen Hall].
    subst phi. split.
    + simpl. lia.
    + intros x Hx. simpl in Hx. destruct Hx as [Hxs | Hxt].
      * subst x; exact Hs.
      * exact (Hall x Hxt).
  - intros [Hlen Hall]. destruct phi as [|s t].
    + simpl in Hlen. lia.
    + simpl in Hlen.
      assert (Hs : In s a) by (apply Hall; simpl; left; reflexivity).
      assert (Ht : forall x, In x t -> In x a) by
        (intros x Hx; apply Hall; simpl; right; exact Hx).
      assert (Hlent : length t = k) by lia.
      assert (Hwk : In t (words a k)) by
        (apply (proj2 (IH t)); split; [exact Hlent | exact Ht]).
      simpl. apply in_flat_map. exists s. split; [exact Hs |].
      apply in_map_iff. exists t. split; [reflexivity | exact Hwk].
Qed.

(* Symbol weight of a member is bounded by the whole formula's size. *)
Lemma sym_size_le_size_of_mem_enum : forall (phi : formula) (s : Sym),
  In s phi -> sym_size s <= size phi.
Proof.
  induction phi as [|a t IH]; intros s Hs; simpl in Hs.
  - contradiction.
  - destruct Hs as [Heq | Hrest].
    + subst s; simpl; lia.
    + specialize (IH s Hrest); simpl; lia.
Qed.

(* Every size-bounded formula is enumerated by formulas_upto.
   The converse is NOT claimed: formulas_upto is a finite SUPERSET, which
   is sufficient for the finiteness argument in F2_RR.v. *)
Lemma size_mem_formulas_upto : forall (n : nat) (phi : formula),
  size phi <= n -> In phi (formulas_upto n).
Proof.
  intros n phi Hsize.
  unfold formulas_upto.
  apply in_flat_map. exists (length phi). split.
  - rewrite in_seq. pose proof (length_le_size phi). lia.
  - apply (proj2 (mem_words (syms_upto n) (length phi) phi)).
    split; [reflexivity |].
    intros s Hs. apply syms_upto_spec.
    pose proof (sym_size_le_size_of_mem_enum phi s Hs). lia.
Qed.

(* formulas_upto n is a finite List (built by flat_map over seq), so it
   already IS a finite candidate set; no Finset dependency needed. *)
Lemma formulas_upto_is_list : forall n : nat, exists l : list formula,
  l = formulas_upto n.
Proof. intro n; exists (formulas_upto n); reflexivity. Qed.
