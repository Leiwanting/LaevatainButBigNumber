(* F3_Interpretation.v -- Stage F3 (G1: interpretable fragment)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 ("each layer contains the previous
   language/theory as an INTERPRETABLE FRAGMENT") and section 7(a); serves
   STATUS.md #6, #7, #8 (grade A).

   Parallel to lean/F3_Interpretation.lean on the Coq route. The demand
   "old formula verbatim keeps uniquely naming" (NamingExpansion of
   F3_Monotonicity.v) is refuted for a bare oracle swap by
   g1_not_automatic. DEFINITION.md says INTERPRETABLE FRAGMENT, not verbatim:
   an Interpretation is a translation tr : formula -> formula with bounded
   size overhead K preserving unique naming; NamingExpansion is exactly
   tr = id, K = 0.

   MACHINE-CHECKED (combinatorial half under an Interpretation):
     - namList_mono_via / RR_mono_via (budget shift n+K);
     - DiagonalGainVia / RR_strict_via;
     - interp_of_namingExpansion (unifies the previous interface);
     - Rk_succ_eq_RRf, G1Closed, hierarchy_step_strict_via;
     - toyInterp / toy_*: a NON-IDENTITY interpretation between DIFFERENT
       semantics, so the interface is NOT vacuous.

   REMAINING GAP (G1'): constructing an Interpretation for the REAL pair
     satStr M f -> satStr M (RRf M f) needs "the new oracle graph encodes
     the old one" plus object-language definability; NOT proved here
     (F2_Sat.Model keeps the ambient theory opaque). G1 is reduced from a
     vague phrase to a precise existence statement (G1Closed), not closed.
   NO axioms, NO large cardinals, NO Admitted. STATUS.md's 15 grades unchanged.

   Dependencies are loaded once by All.v (single topological Load chain). *)

(* Dependencies: F1_Syntax.v -> ... -> F3_Monotonicity.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia Coq.Logic.Classical.
Import ListNotations.

(* An interpretation of sat inside sat': a translation with bounded
   extra symbol cost K, preserving unique naming. *)
Record Interpretation (sat sat' : formula -> nat -> Prop) (K : nat) : Type := {
  tr : formula -> formula;
  preserves : forall phi m, UniqueNames sat phi m -> UniqueNames sat' (tr phi) m;
  bound : forall phi, size (tr phi) <= size phi + K
}.

(* The previous interface is exactly the identity interpretation. *)
Definition interp_of_namingExpansion (sat sat' : formula -> nat -> Prop)
  (h : NamingExpansion sat sat') : Interpretation sat sat' 0.
Proof.
  refine {| tr := fun phi => phi; preserves := h |}.
  intro phi. simpl. lia.
Defined.

Lemma namList_mono_via (sat sat' : formula -> nat -> Prop) (K n : nat)
  (I : Interpretation sat sat' K) :
  forall m, In m (namList sat n) -> In m (namList sat' (n + K)).
Proof.
  intros m hm.
  apply (proj2 (namList_exact sat' (n + K) m)).
  destruct (proj1 (namList_exact sat n m) hm) as [phi [hlen hu]].
  exists (tr sat sat' K I phi). split.
  - pose proof (bound sat sat' K I phi) as hb; lia.
  - exact (preserves sat sat' K I phi m hu).
Qed.

Lemma RR_mono_via (sat sat' : formula -> nat -> Prop) (K n : nat)
  (I : Interpretation sat sat' K) : RR sat n <= RR sat' (n + K).
Proof.
  unfold RR.
  pose proof (listMax_mono_of_subset (namList sat n) (namList sat' (n + K))
               (namList_mono_via sat sat' K n I)).
  lia.
Qed.

Lemma RR_mono_of_namingExpansion (sat sat' : formula -> nat -> Prop) (n : nat)
  (h : NamingExpansion sat sat') : RR sat n <= RR sat' n.
Proof.
  (* The jsCoq kernel rejects `simpa` (ltac_use_default); use RR_mono
     from F3_Monotonicity.v, which is exactly the K = 0 specialisation. *)
  apply (RR_mono sat sat' n h).
Qed.

(* Strictness with a budget shift: a new formula of budget n+K naming a
   number above the OLD maximum. *)
Definition DiagonalGainVia (sat sat' : formula -> nat -> Prop)
  (n K : nat) : Prop :=
  exists (phi : formula) (m : nat),
    size phi <= n + K /\ UniqueNames sat' phi m /\ listMax (namList sat n) < m.

(* Strictness itself does not consume I; kept for narrative alignment. *)
Lemma RR_strict_via (sat sat' : formula -> nat -> Prop) (K n : nat)
  (_I : Interpretation sat sat' K) (g : DiagonalGainVia sat sat' n K) :
  RR sat n < RR sat' (n + K).
Proof.
  destruct g as [phi [m [hlen [hu hbig]]]].
  pose proof (le_listMax (namList sat' (n + K)) m
               ((proj2 (namList_exact sat' (n + K) m))
                 (ex_intro _ phi (conj hlen hu)))) as hle.
  unfold RR; lia.
Qed.

(* The new oracle IS R_{k+1}. *)
Lemma Rk_succ_eq_RRf (M : Model) (k n : nat) :
  Rk M (k + 1) n = RRf M (Rk M k) n.
Proof. rewrite (Rk_succ M k). reflexivity. Qed.

(* G1 reduced to a precise existence statement. *)
Definition G1Closed (M : Model) (f : nat -> nat) (K : nat) : Prop :=
  exists _I : Interpretation (satStr M f) (satStr M (RRf M f)) K, True.

Lemma hierarchy_step_mono_via (M : Model) (k K n : nat)
  (g1 : G1Closed M (Rk M k) K) :
  RR (satStr M (Rk M k)) n <=
  RR (satStr M (RRf M (Rk M k))) (n + K).
Proof.
  destruct g1 as [I _]. exact (RR_mono_via _ _ K n I).
Qed.

Lemma hierarchy_step_strict_via (M : Model) (k K n : nat)
  (g1 : G1Closed M (Rk M k) K)
  (g2 : DiagonalGainVia (satStr M (Rk M k))
                        (satStr M (RRf M (Rk M k))) n K) :
  RR (satStr M (Rk M k)) n <
  RR (satStr M (RRf M (Rk M k))) (n + K).
Proof.
  destruct g1 as [I _]. exact (RR_strict_via _ _ K n I g2).
Qed.

(* ---- A non-identity interpretation between different semantics ---- *)
Definition toyA : formula -> nat -> Prop := fun phi m => phi = [] /\ m = 3.
Definition toyB : formula -> nat -> Prop := fun phi m =>
  (phi = [Smem] /\ m = 3) \/ (phi = [Seq] /\ m = 7).

Definition toyInterp : Interpretation toyA toyB 1.
Proof.
  refine {| tr := fun _ => [Smem] |}.
  - intros phi m hu.
    unfold UniqueNames, toyA, toyB in *.
    destruct hu as [[Hphi Hm3] Hun].
    split.
    + left. split; [reflexivity | lia].
    + intros m' hm'.
      destruct hm' as [h | h].
      * lia.
      * destruct h as [hbad _]. discriminate hbad.
  - intro phi. simpl. pose proof (sym_size_pos Smem). lia.
Defined.

Lemma toyInterp_nontrivial : tr toyA toyB 1 toyInterp [Seq] <> [Seq].
Proof.
  intro h. cbn in h. discriminate h.
Qed.

Lemma toy_namList_mono (n : nat) :
  forall m, In m (namList toyA n) -> In m (namList toyB (n + 1)).
Proof. exact (namList_mono_via toyA toyB 1 n toyInterp). Qed.

Lemma toy_RR_mono (n : nat) : RR toyA n <= RR toyB (n + 1).
Proof. exact (RR_mono_via toyA toyB 1 n toyInterp). Qed.

Lemma toyA_namList_bound (n : nat) :
  forall m, In m (namList toyA n) -> m < 7.
Proof.
  intros m hm.
  destruct (proj1 (namList_exact toyA n m) hm) as [phi [hlen hu]].
  unfold UniqueNames, toyA in hu.
  lia.
Qed.

Lemma toy_gain_via (n : nat) : DiagonalGainVia toyA toyB n 1.
Proof.
  exists [Seq], 7. split; [simpl; pose proof (sym_size_pos Seq); lia |]. split.
  - unfold UniqueNames, toyB. split.
    + right. split; reflexivity.
    + intros m' hm'.
      destruct hm' as [h | h].
      * destruct h as [hbad _]. discriminate hbad.
      * lia.
  - pose proof (listMax_le_pred (namList toyA n) 7 (toyA_namList_bound n)).
    lia.
Qed.

Lemma toy_RR_strict_via (n : nat) : RR toyA n < RR toyB (n + 1).
Proof. exact (RR_strict_via toyA toyB 1 n toyInterp (toy_gain_via n)). Qed.
