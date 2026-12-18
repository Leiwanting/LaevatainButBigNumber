(* F3_Monotonicity.v -- Stage F3 (A-grade monotonicity, combinatorial half)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 ("each layer contains the previous
   as an interpretable fragment ... language strictly expands =>
   diagonalisation monotonicity") and section 7(a); serves STATUS.md
   #6, #7, #8 (grade A).

   Parallel to lean/F3_Monotonicity.lean on the Coq route. MACHINE-CHECKED:
     - NamingExpansion, namList_mono / RR_mono (RR cannot decrease);
     - DiagonalGain, RR_strict_of_gain, hierarchy_step_strict;
     - toy_gain / toy_strict (the strictness theorem is NOT vacuous);
     - g1_not_automatic: a MECHANISTIC counterexample showing that a bare
       oracle-graph change does NOT preserve unique naming.

   NOT PROVED (the gaps; #6/#7/#8 STAY A):
     (G1) NamingExpansion is not automatic for satStr M f -> satStr M (RRf M f).
     (G2) DiagonalGain for the REAL Sat_f is the Rayo diagonalisation lemma.
   NO axioms, NO large cardinals, NO Admitted. STATUS.md's 15 grades unchanged.

   Dependencies are loaded once by All.v (single topological Load chain). *)

(* Dependencies: F1_Syntax.v -> ... -> F3_Hierarchy.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia Coq.Logic.Classical.
Import ListNotations.

(* Semantic expansion: everything uniquely named before stays uniquely
   named afterwards. Formal counterpart of "interpretable fragment". *)
Definition NamingExpansion (sat sat' : formula -> nat -> Prop) : Prop :=
  forall phi m, UniqueNames sat phi m -> UniqueNames sat' phi m.

Lemma namingExpansion_refl (sat : formula -> nat -> Prop) :
  NamingExpansion sat sat.
Proof. intros phi m h; exact h. Qed.

Lemma namList_mono (sat sat' : formula -> nat -> Prop) (n : nat)
  (h : NamingExpansion sat sat') :
  forall m, In m (namList sat n) -> In m (namList sat' n).
Proof.
  intros m hm.
  apply (proj2 (namList_exact sat' n m)).
  destruct (proj1 (namList_exact sat n m) hm) as [phi [hlen hu]].
  exists phi. split; [exact hlen | exact (h phi m hu)].
Qed.

Lemma listMax_mono_of_subset (l l' : list nat)
  (h : forall m, In m l -> In m l') : listMax l <= listMax l'.
Proof.
  induction l as [|a t IH]; simpl.
  - lia.
  - pose proof (le_listMax l' a (h a (or_introl eq_refl))) as ha.
    pose proof (IH (fun m hm => h m (or_intror hm))) as ht.
    lia.
Qed.

Lemma RR_mono (sat sat' : formula -> nat -> Prop) (n : nat)
  (h : NamingExpansion sat sat') : RR sat n <= RR sat' n.
Proof.
  unfold RR.
  pose proof (listMax_mono_of_subset (namList sat n) (namList sat' n)
               (namList_mono sat sat' n h)).
  lia.
Qed.

(* The precise A-grade gap: a NEW formula of budget n naming a number
   strictly above the OLD maximum (Rayo diagonalisation existence). *)
Definition DiagonalGain (sat sat' : formula -> nat -> Prop) (n : nat) : Prop :=
  exists (phi : formula) (m : nat),
    size phi <= n /\ UniqueNames sat' phi m /\ listMax (namList sat n) < m.

(* Strictness does NOT consume the expansion hypothesis; it is kept to
   align with the "language expansion" narrative of RR_mono. *)
Lemma RR_strict_of_gain (sat sat' : formula -> nat -> Prop) (n : nat)
  (_h : NamingExpansion sat sat') (g : DiagonalGain sat sat' n) :
  RR sat n < RR sat' n.
Proof.
  destruct g as [phi [m [hlen [hu hbig]]]].
  pose proof (le_listMax (namList sat' n) m
               ((proj2 (namList_exact sat' n m)) (ex_intro _ phi (conj hlen hu)))) as hle.
  unfold RR; lia.
Qed.

Lemma Rk_step_eq (M : Model) (k n : nat) :
  Rk M (k + 1) n = RR (satStr M (Rk M k)) n.
Proof.
  replace (k + 1) with (S k) by lia.
  cbn [Rk]. unfold RRf, RRof. reflexivity.
Qed.

Lemma hierarchy_step_strict (M : Model) (k n : nat)
  (hmono : NamingExpansion (satStr M (Rk M k))
                           (satStr M (RRf M (Rk M k))))
  (g : DiagonalGain (satStr M (Rk M k))
                    (satStr M (RRf M (Rk M k))) n) :
  RR (satStr M (Rk M k)) n < RR (satStr M (RRf M (Rk M k))) n.
Proof. exact (RR_strict_of_gain _ _ n hmono g). Qed.

(* ---- Sanity: the interface is not vacuous (toy, NOT real Sat_f) ---- *)
Definition toyEmpty : formula -> nat -> Prop := fun _ _ => False.
Definition toyOne : formula -> nat -> Prop := fun phi m => phi = [] /\ m = 1.

Lemma toy_expansion : NamingExpansion toyEmpty toyOne.
Proof. intros phi m h; exfalso; exact (proj1 h). Qed.

Lemma listMax_eq_zero_of_no_mem (l : list nat)
  (h : forall m, ~ In m l) : listMax l = 0.
Proof.
  destruct l as [|a t].
  - reflexivity.
  - exfalso. apply (h a). left; reflexivity.
Qed.

Lemma toy_gain (n : nat) : DiagonalGain toyEmpty toyOne n.
Proof.
  exists [], 1. split.
  - simpl; lia.
  - split.
    + unfold UniqueNames, toyOne. split.
      * simpl; auto.
      * intros m' hm'; exact (proj2 hm').
    + rewrite (listMax_eq_zero_of_no_mem (namList toyEmpty n)).
      * lia.
      * intros m hm.
        destruct (proj1 (namList_exact toyEmpty n m) hm) as [phi [hlen hu]].
        exact (proj1 hu).
Qed.

Lemma toy_strict (n : nat) : RR toyEmpty n < RR toyOne n.
Proof. exact (RR_strict_of_gain toyEmpty toyOne n toy_expansion (toy_gain n)). Qed.

(* ---- G1 made checkable: a bare oracle change breaks unique naming ---- *)
Definition natModel : Model :=
  {| D := nat; memR := fun _ _ => False; eqR := fun a b => a = b;
     natEmb := fun n => n |}.

Definition phiOracle : formula := encode (Foracle 0 1).

(* Under Coq's constant assignment, the oracle clause reduces to f m = m.
   fOnly3 satisfies it exactly at m = 3; fDiag satisfies it everywhere. *)
Definition fOnly3 : nat -> nat :=
  fun n => if Nat.eq_dec n 3 then 3 else n + 1.
Definition fDiag : nat -> nat := fun n => n.

Lemma satStr_fOnly3 (m : nat) :
  satStr natModel fOnly3 phiOracle m <-> m = 3.
Proof.
  unfold phiOracle. rewrite oracle_satStr.
  cbn [assignOf natEmb natModel].
  split.
  - intros [a [b [Ha [Hb Hf]]]].
    subst a; subst b.
    unfold fOnly3 in Hf.
    destruct (Nat.eq_dec m 3) as [h | h].
    + exact h.
    + lia.
  - intro hm; subst m.
    exists 3, 3. unfold fOnly3.
    destruct (Nat.eq_dec 3 3) as [h | h].
    + repeat split; reflexivity.
    + contradiction.
Qed.

Lemma satStr_fDiag (m : nat) : satStr natModel fDiag phiOracle m <-> True.
Proof.
  unfold phiOracle. rewrite oracle_satStr.
  cbn [assignOf natEmb natModel].
  split.
  - intros _. exact I.
  - intros _.
    exists m, m.
    repeat split; reflexivity.
Qed.

Lemma g1_not_automatic :
  ~ NamingExpansion (satStr natModel fOnly3) (satStr natModel fDiag).
Proof.
  intro h.
  assert (hu : UniqueNames (satStr natModel fOnly3) phiOracle 3).
  { unfold UniqueNames. split.
    - apply (proj2 (satStr_fOnly3 3)); reflexivity.
    - intros m' hm'; exact (proj1 (satStr_fOnly3 m') hm'). }
  pose proof (h phiOracle 3 hu) as hu'.
  pose proof (proj2 (satStr_fDiag 4) I) as h4.
  pose proof (proj2 hu' 4 h4) as h43.
  lia.
Qed.
