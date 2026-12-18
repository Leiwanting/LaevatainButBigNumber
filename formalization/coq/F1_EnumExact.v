(* F1_EnumExact.v -- Stage F1 (exact bounded formula set)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 1 (|phi| counts SYMBOL WEIGHTS) and
   section 2; serves STATUS.md assertion #1 and the F1 exit criterion.

   WHY: formulas_upto n enumerates words of SYMBOL COUNT <= n, but |phi|
   is the sum of symbol weights. The reverse implication is FALSE; this
   file filters to the exact |phi| <= n set. NO axioms, NO semantics. *)

(* Dependencies: F1_Syntax.v, F1_Enum.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.PeanoNat Coq.micromega.Lia.
Import ListNotations.

(* Reverse direction of the alphabet enumeration. *)
Lemma syms_upto_bound : forall (n : nat) (s : Sym),
  In s (syms_upto n) -> sym_size s <= n.
Proof.
  intros n s H. destruct n as [|k].
  - simpl in H. contradiction.
  - destruct s; simpl; try lia.
    unfold syms_upto in H. rewrite in_app_iff in H.
    destruct H as [Hfix | Hvar].
    + simpl in Hfix. intuition discriminate.
    + rewrite in_var_syms in Hvar. lia.
Qed.

Lemma syms_upto_spec_iff : forall (n : nat) (s : Sym),
  In s (syms_upto n) <-> sym_size s <= n.
Proof.
  intros n s. split.
  - apply syms_upto_bound.
  - apply syms_upto_spec.
Qed.

(* The exact candidate set: |phi| = sum of symbol weights <= n. *)
Definition formulas_exact (n : nat) : list formula :=
  filter (fun phi => Nat.leb (size phi) n) (formulas_upto n).

Lemma mem_formulas_exact : forall (n : nat) (phi : formula),
  In phi (formulas_exact n) <-> size phi <= n.
Proof.
  intros n phi. unfold formulas_exact. rewrite filter_In. split.
  - intros [_ Htrue]. apply Nat.leb_le. exact Htrue.
  - intro H. split.
    + apply size_mem_formulas_upto. exact H.
    + apply Nat.leb_le. exact H.
Qed.

Lemma size_mem_formulas_exact : forall (n : nat) (phi : formula),
  size phi <= n -> In phi (formulas_exact n).
Proof. intros n phi H; apply (proj2 (mem_formulas_exact n phi)); exact H. Qed.

Lemma formulas_exact_subset : forall (n : nat) (phi : formula),
  In phi (formulas_exact n) -> In phi (formulas_upto n).
Proof.
  intros n phi H. unfold formulas_exact in H. rewrite filter_In in H. exact (proj1 H).
Qed.

(* The finite superset really is STRICT: [x_1; x_1] has 2 symbols but
   weight 4, so it is in formulas_upto 2 though 4 <= 2 is false. *)
Lemma formulas_upto_strict_superset :
  exists (n : nat) (phi : formula), In phi (formulas_upto n) /\ ~ size phi <= n.
Proof.
  exists 2, [Svar 1; Svar 1]. split.
  - unfold formulas_upto. apply in_flat_map. exists 2. split.
    + rewrite in_seq. lia.
    + apply (proj2 (mem_words (syms_upto 2) 2 [Svar 1; Svar 1])).
      split; [reflexivity |].
      intros s Hs. simpl in Hs. destruct Hs as [Heq | Hs']; [subst s | idtac].
      * apply syms_upto_spec. simpl. lia.
      * destruct Hs' as [Heq | Hnil]; [subst s | contradiction].
        apply syms_upto_spec. simpl. lia.
  - simpl. lia.
Qed.
