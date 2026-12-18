(* F2_Nam.v -- Stage F2 (abstract semantic interface, name set, RR)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 2 ("Nam_f(n) is finite",
   "RR(f)(n) := 1 + max Nam_f(n)", "max empty := 0"); serves STATUS.md
   assertion #1 at the semantic layer.

   HONESTY BOUNDARY: `sat : formula -> nat -> Prop` is an OPAQUE PARAMETER.
   No Tarski clauses, no O_f semantics, no set theory are introduced here;
   those belong to F2_Sat.v / F2_Oracle.v. This file proves only the
   COMBINATORIAL half of #1: a finite exact candidate set gives a finite
   name list and a unique RR.

   Choice: uses Coq STANDARD LIBRARY modules
     Coq.Logic.Classical (excluded middle),
     Coq.Logic.ClassicalChoice (choice),
     Coq.Logic.IndefiniteDescription (constructive_indefinite_description).
   These are standard logical principles, parallel to Lean's
   Classical.choose in F2_Nam.lean. NO large cardinals, NO universe axiom,
   NO self-declared axioms, NO Admitted.

   Dependencies are loaded once by All.v (single topological Load chain). *)

(* Dependencies: F1_Syntax.v -> F1_Enum.v -> F1_EnumExact.v (loaded once by All.v). *)

Require Import Coq.Logic.Classical Coq.Logic.ClassicalChoice
               Coq.Logic.IndefiniteDescription
               Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat Coq.micromega.Lia.
Import ListNotations.

(* A formula uniquely names m under the opaque semantics sat. *)
Definition UniqueNames (sat : formula -> nat -> Prop)
  (phi : formula) (m : nat) : Prop :=
  sat phi m /\ forall m', sat phi m' -> m' = m.

(* The relation used by choice: either None (no unique name) or Some m
   (m is the unique name). NameRel_total below is proved in Prop using
   classic. *)
Definition NameRel (sat : formula -> nat -> Prop)
  (phi : formula) (o : option nat) : Prop :=
  (o = None /\ ~ exists m, UniqueNames sat phi m) \/
  (exists m, o = Some m /\ UniqueNames sat phi m).

Lemma NameRel_total (sat : formula -> nat -> Prop) :
  forall phi, exists o, NameRel sat phi o.
Proof.
  intro phi. destruct (classic (exists m, UniqueNames sat phi m)) as [H | Hn].
  - destruct H as [m Hm]. exists (Some m). right. exists m. auto.
  - exists None. left. auto.
Qed.

Definition nameChoice (sat : formula -> nat -> Prop) :
  exists f : formula -> option nat, forall x, NameRel sat x (f x) :=
  @choice formula (option nat) (NameRel sat) (NameRel_total sat).

Definition namedBy (sat : formula -> nat -> Prop) : formula -> option nat :=
  proj1_sig (constructive_indefinite_description
    (fun f : formula -> option nat => forall x, NameRel sat x (f x))
    (nameChoice sat)).

Lemma namedBy_spec (sat : formula -> nat -> Prop) (phi : formula) :
  NameRel sat phi (namedBy sat phi).
Proof.
  unfold namedBy.
  exact ((proj2_sig (constructive_indefinite_description
    (fun f : formula -> option nat => forall x, NameRel sat x (f x))
    (nameChoice sat))) phi).
Qed.

Lemma namedBy_eq_some (sat : formula -> nat -> Prop)
  (phi : formula) (m : nat) :
  namedBy sat phi = Some m <-> UniqueNames sat phi m.
Proof.
  pose proof (namedBy_spec sat phi) as H. unfold NameRel in H.
  destruct H as [[Heq Hn] | Hex].
  - split.
    + intro Hc. congruence.
    + intro Hu. exfalso. apply Hn. exists m. exact Hu.
  - destruct Hex as [m' [Heq Hu']].
    split.
    + intro Hc. rewrite Heq in Hc. injection Hc as Hmm. subst m'. exact Hu'.
    + intro Hu. destruct Hu' as [Hsat Hun].
      assert (Heqm : m = m') by exact (Hun m (proj1 Hu)).
      subst m. exact Heq.
Qed.

(* namList over the finite EXACT candidate set, via the standard
   in_flat_map lemma. The list is finite by construction. *)
Definition namList (sat : formula -> nat -> Prop) (n : nat) : list nat :=
  flat_map (fun phi => match namedBy sat phi with
                       | Some m => [m]
                       | None => []
                       end) (formulas_exact n).

Theorem mem_namList (sat : formula -> nat -> Prop) (n : nat) (m : nat) :
  In m (namList sat n) <->
    exists phi, In phi (formulas_exact n) /\ UniqueNames sat phi m.
Proof.
  unfold namList. rewrite in_flat_map. split.
  - intros [phi [Hin Hm]]. exists phi. split; [exact Hin |].
    destruct (namedBy sat phi) as [y |] eqn:Hf.
    + simpl in Hm. destruct Hm as [Heq | Hbad].
      * subst y. apply (namedBy_eq_some sat phi m). exact Hf.
      * contradiction.
    + simpl in Hm. contradiction.
  - intros [phi [Hin Hu]]. exists phi. split; [exact Hin |].
    pose proof (proj2 (namedBy_eq_some sat phi m) Hu) as Hf.
    rewrite Hf. simpl. left. reflexivity.
Qed.

(* DEFINITION.md section 2's Nam_f(n), as a machine-checked equivalence. *)
Theorem namList_exact (sat : formula -> nat -> Prop) (n : nat) (m : nat) :
  In m (namList sat n) <-> exists phi, size phi <= n /\ UniqueNames sat phi m.
Proof.
  rewrite mem_namList. split.
  - intros [phi [Hin Hu]].
    exists phi. split; [exact (proj1 (mem_formulas_exact n phi) Hin) | exact Hu].
  - intros [phi [Hlen Hu]].
    exists phi. split; [exact (proj2 (mem_formulas_exact n phi) Hlen) | exact Hu].
Qed.

Theorem size_bounded_named (sat : formula -> nat -> Prop) (n : nat)
  (phi : formula) (m : nat) (hlen : size phi <= n)
  (hu : UniqueNames sat phi m) : In m (namList sat n).
Proof.
  exact ((proj2 (namList_exact sat n m)) (ex_intro _ phi (conj hlen hu))).
Qed.

(* Maximum of a finite list of naturals; max [] := 0. *)
Fixpoint listMax (l : list nat) : nat :=
  match l with
  | [] => 0
  | a :: t => Nat.max a (listMax t)
  end.

Lemma le_listMax (l : list nat) : forall m, In m l -> m <= listMax l.
Proof.
  induction l as [|a t IH]; intros m Hm; simpl.
  - contradiction.
  - destruct Hm as [Heq | Ht].
    + subst m. apply Nat.le_max_l.
    + apply Nat.le_trans with (m := listMax t).
      * apply IH. exact Ht.
      * apply Nat.le_max_r.
Qed.

Lemma listMax_le_pred (l : list nat) (N : nat) (h : forall m, In m l -> m < N) :
  listMax l <= N - 1.
Proof.
  induction l as [|a t IH].
  - simpl. lia.
  - simpl.
    assert (hN : a < N) by (apply h; left; reflexivity).
    assert (ht : forall m, In m t -> m < N) by
      (intros m hm; apply h; right; exact hm).
    pose proof (IH ht) as ht'.
    lia.
Qed.

(* RR(f)(n) := 1 + max Nam_f(n),  max empty := 0. *)
Definition RR (sat : formula -> nat -> Prop) (n : nat) : nat :=
  listMax (namList sat n) + 1.

Definition RRUpper (sat : formula -> nat -> Prop) (n : nat) (N : nat) : Prop :=
  0 < N /\ forall m, In m (namList sat n) -> m < N.

Lemma RR_upper (sat : formula -> nat -> Prop) (n : nat) :
  forall m, In m (namList sat n) -> m < RR sat n.
Proof.
  intros m hm.
  pose proof (le_listMax (namList sat n) m hm) as h.
  unfold RR.
  lia.
Qed.

Lemma RR_is_upper (sat : formula -> nat -> Prop) (n : nat) :
  RRUpper sat n (RR sat n).
Proof.
  split.
  - unfold RR.
    lia.
  - apply RR_upper.
Qed.

Lemma RR_minimal (sat : formula -> nat -> Prop) (n : nat) (N : nat)
  (h : RRUpper sat n N) : RR sat n <= N.
Proof.
  destruct h as [hNpos hUp].
  pose proof (listMax_le_pred (namList sat n) N hUp) as hle.
  unfold RR.
  lia.
Qed.

(* STATUS.md #1, semantic half: RR(f)(n) exists and is unique. *)
Theorem RR_exists_unique (sat : formula -> nat -> Prop) (n : nat) :
  exists N, RRUpper sat n N /\
    (forall N', RRUpper sat n N' -> N <= N') /\
    (forall N', RRUpper sat n N' ->
       (forall N'', RRUpper sat n N'' -> N' <= N'') -> N' = N).
Proof.
  exists (RR sat n).
  split.
  - exact (RR_is_upper sat n).
  - split.
    + intros N' hN'. exact (RR_minimal sat n N' hN').
    + intros N' hN' hmin.
      pose proof (hmin (RR sat n) (RR_is_upper sat n)) as h1.
      pose proof (RR_minimal sat n N' hN') as h2.
      lia.
Qed.

(* Sanity: under the everywhere-false semantics nothing is nameable. *)
Lemma namList_empty_of_sat_false (n : nat) :
  forall m, ~ In m (namList (fun _ _ => False) n).
Proof.
  intros m hm.
  apply (proj1 (namList_exact (fun _ _ => False) n m)) in hm.
  destruct hm as [phi [hlen hu]].
  exact (proj1 hu).
Qed.
