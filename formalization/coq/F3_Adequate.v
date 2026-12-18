(* F3_Adequate.v -- Stage F3 (A-grade argument as ONE precise interface)
   for Laevatain's Number.
   Corresponds to DEFINITION.md sections 3, 4, 7(a); serves STATUS.md
   #6 ("Rayo's Number < L"), #7, #8 (grade A).

   Parallel to lean/F3_Adequate.lean on the Coq route. The two remaining
   gaps (G1' = Interpretation for the real oracle step, G2 = Rayo
   diagonalisation existence) are collapsed into ONE explicit record
   AdequateStep M f K, with fields interp and gain. MACHINE-CHECKED:
     - step_strict_of_adequate (one R_k -> R_{k+1} strict step);
     - namList_budget_mono / RR_budget_mono (pure combinatorics);
     - chain_strict (the k+1-step chain, by induction on k);
     - rayo_lt_L_of_adequate (CONDITIONAL #6: R_1(N) < R_10(N + 9K));
     - rayo_lt_L_literal_of_adequate0 (literal #6 when K = 0);
     - budget_shift_necessary (a checked toy where the 9K shift is
       a REAL cost, not cosmetic).

   THIS IS NOT A PROOF OF #6. AdequateStep is an unconstructed parameter
   (a Record FIELD, NOT an axiom); F2_Sat.Model keeps the ambient theory
   opaque, so neither interp nor gain is discharged here. #6/#7/#8
   STAY A; STATUS.md's 15 grades are unchanged.
   NO axioms, NO large cardinals, NO Admitted.

   Dependencies are loaded once by All.v (single topological Load chain). *)

(* Dependencies: F1_Syntax.v -> ... -> F3_Interpretation.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia Coq.Logic.Classical.
Import ListNotations.

(* ONE explicit hypothesis capturing both gaps. *)
Record AdequateStep (M : Model) (f : nat -> nat) (K : nat) : Type := {
  interp : Interpretation (satStr M f) (satStr M (RRf M f)) K;
  gain : forall n, DiagonalGainVia (satStr M f) (satStr M (RRf M f)) n K
}.

Lemma interp_of_adequate (M : Model) (f : nat -> nat) (K : nat)
  (A : AdequateStep M f K) : G1Closed M f K.
Proof. exists (interp M f K A). exact I. Qed.

(* One R_k -> R_{k+1} step, strict, with budget shift K. *)
Lemma step_strict_of_adequate (M : Model) (f : nat -> nat)
  (K n : nat) (A : AdequateStep M f K) :
  RR (satStr M f) n < RR (satStr M (RRf M f)) (n + K).
Proof.
  exact (RR_strict_via (satStr M f) (satStr M (RRf M f)) K n
           (interp M f K A) (gain M f K A n)).
Qed.

(* RR is monotone in the budget itself (pure combinatorics, fully proved). *)
Lemma namList_budget_mono (sat : formula -> nat -> Prop) (n n' : nat)
  (h : n <= n') : forall m, In m (namList sat n) -> In m (namList sat n').
Proof.
  intros m hm.
  apply (proj2 (namList_exact sat n' m)).
  destruct (proj1 (namList_exact sat n m) hm) as [phi [hlen hu]].
  exists phi. split; [lia | exact hu].
Qed.

Lemma RR_budget_mono (sat : formula -> nat -> Prop) (n n' : nat)
  (h : n <= n') : RR sat n <= RR sat n'.
Proof.
  unfold RR.
  pose proof (listMax_mono_of_subset (namList sat n) (namList sat n')
               (namList_budget_mono sat n n' h)).
  lia.
Qed.

(* The k+1-step chain, from an AdequateStep at each of the first k+1 layers. *)
Lemma chain_strict (M : Model) (K : nat) : forall k,
  (forall j, j < k + 1 -> AdequateStep M (Rk M j) K) ->
  forall n, RR (satStr M (Rk M 0)) n <
    RR (satStr M (Rk M (k + 1))) (n + (k + 1) * K).
Proof.
  intro k. induction k as [|k IH].
  - intros A n.
    pose proof (step_strict_of_adequate M (Rk M 0) K n
                 (A 0 (ltac:(lia)))) as hst.
    rewrite (Rk_succ M 0).
    replace (n + (0 + 1) * K) with (n + K) by lia.
    exact hst.
  - intros A n.
    pose proof (IH (fun j hj => A j (ltac:(lia))) n) as hih.
    pose proof (step_strict_of_adequate M (Rk M (k + 1)) K
                 (n + (k + 1) * K) (A (k + 1) (ltac:(lia)))) as hst.
    assert (hSk : S k + 1 = (k + 1) + 1) by lia.
    rewrite hSk.
    rewrite (Rk_succ M (k + 1)).
    replace (n + ((k + 1) + 1) * K) with (n + (k + 1) * K + K) by nia.
    exact (Nat.lt_trans _ _ _ hih hst).
Qed.

(* CONDITIONAL #6. The right-hand budget is N + 9K, not N: L = R_10(N)
   is evaluated at the ORIGINAL budget, so the literal claim still needs
   K = 0 (or a gain with no budget shift). *)
Lemma rayo_lt_L_of_adequate (M : Model) (K : nat)
  (A : forall j, j < 9 -> AdequateStep M (Rk M j) K) :
  Rk M 1 (10 ^ 100) < Rk M 10 (10 ^ 100 + 9 * K).
Proof.
  pose proof (chain_strict M K 8 A (10 ^ 100)) as h.
  (* Rk M 1 / Rk M 10 unfold (Fixpoint iota + delta) to RR-of-satStr;
     8+1 is convertible to 9, so the chain conclusion matches. *)
  change (RR (satStr M (Rk M 0)) (10 ^ 100) <
          RR (satStr M (Rk M 9)) (10 ^ 100 + 9 * K)).
  exact h.
Qed.

(* K = 0: the shift vanishes and we get the LITERAL #6 form. *)
Lemma rayo_lt_L_literal_of_adequate0 (M : Model)
  (A : forall j, j < 9 -> AdequateStep M (Rk M j) 0) :
  Rk M 1 (10 ^ 100) < Rk M 10 (10 ^ 100).
Proof.
  pose proof (rayo_lt_L_of_adequate M 0 A) as h.
  replace (10 ^ 100 + 9 * 0) with (10 ^ 100) in h by lia.
  exact h.
Qed.

(* ---- Why the shift cannot be dropped in general ---- *)
Lemma namList_toyB_0_empty : forall m, ~ In m (namList toyB 0).
Proof.
  intros m hm.
  destruct (proj1 (namList_exact toyB 0 m) hm) as [phi [hlen hu]].
  assert (hphi : phi = []).
  { (* size is a sum of strictly positive symbol weights *)
    destruct phi as [|s t].
    - reflexivity.
    - simpl in hlen. pose proof (sym_size_pos s). lia. }
  subst phi.
  unfold UniqueNames, toyB in hu.
  destruct (proj1 hu) as [h | h].
  - destruct h as [hbad _]. discriminate hbad.
  - destruct h as [hbad _]. discriminate hbad.
Qed.

Lemma RR_toyB_0_le_one : RR toyB 0 <= 1.
Proof.
  pose proof (listMax_eq_zero_of_no_mem (namList toyB 0)
               namList_toyB_0_empty) as h0.
  unfold RR. lia.
Qed.

Lemma three_in_toyA_0 : In 3 (namList toyA 0).
Proof.
  apply (proj2 (namList_exact toyA 0 3)).
  exists []. split; [simpl; lia |].
  unfold UniqueNames, toyA. split.
  - simpl. auto.
  - intros m' hm'. destruct hm' as [_ hm3]. lia.
Qed.

Lemma RR_toyA_0_ge_four : 4 <= RR toyA 0.
Proof.
  pose proof (le_listMax (namList toyA 0) 3 three_in_toyA_0) as h.
  unfold RR. lia.
Qed.

(* A checked toy: strict WITH the shift, but NOT without it. *)
Lemma budget_shift_necessary :
  exists (sat sat' : formula -> nat -> Prop) (n K : nat),
    RR sat n < RR sat' (n + K) /\ ~ RR sat n < RR sat' n.
Proof.
  exists toyA, toyB, 0, 1. split.
  - pose proof (toy_RR_strict_via 0) as h.
    replace (0 + 1) with 1 in h by lia.
    exact h.
  - pose proof RR_toyA_0_ge_four as h1.
    pose proof RR_toyB_0_le_one as h2.
    lia.
Qed.
