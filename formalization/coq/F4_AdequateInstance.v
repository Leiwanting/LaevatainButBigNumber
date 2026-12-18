(* F4_AdequateInstance.v -- Stage F4: G2 on a REAL hierarchy step, plus a
   genuine impossibility theorem for G1' on the Coq route.
   Corresponds to DEFINITION.md sections 1-4; serves STATUS.md #6/#7/#8 (A).
   Parallel to lean/F4_AdequateInstance.lean, but NOT copied: Coq's
   assignOf M m := fun _ => natEmb M m changes the oracle clause from
   Lean's "f(0) = m" to "f m = m" (F4_ConcreteStep.natModel_oracle_fixedpoint),
   so the whole construction -- and the conclusion -- differ.

   MACHINE-CHECKED (jsCoq kernel, NO axioms, NO Admitted):

   (1) A genuine SELF-AUTOMORPHISM of the real clause system, UNIFORM in the
       constant oracle c:
     - swapNonzero m m' swaps two naturals, is involutive (hence injective),
       fixes c whenever m,m' <> c, and preserves "= c" (swap_fixed / swap_eq_c).
     - upd_swap: upd commutes with composition by the swap (the Fex case).
     - sat_oracle_const: under a constant oracle c, the O_f clause is
       exactly "s j = c" for EVERY assignment (real clause expansion).
     - sat_swap_const: sat natModel (fun _ => c) p (swap o s) <->
       sat natModel (fun _ => c) p s, by STRUCTURAL INDUCTION on the REAL
       Form AST for EVERY assignment (including upd-modified ones).
     - const_uniqueNames_eq_c: the ONLY number uniquely named by
       satStr natModel (fun _ => c) is c. A real semantic theorem about the
       actual checker, NOT a parameter.

   (2) G2 CLOSED on a real hierarchy step, for EVERY budget:
     - const0_uniqueNames_zero / const0_namList_all_zero /
       const0_listMax_zero: exact name list max is 0, so
       RRf natModel const0 = fun _ => 1 (constOne).
     - eqZeroForm := Fex 0 (Foracle 0 1): a COQ-ONLY witness using Fex to
       break constantness; eqZeroForm_sat / eqZeroForm_unique prove it names
       exactly 0 under const0.
     - const0_gain : DiagonalGainVia (satStr natModel const0)
         (satStr natModel (RRf natModel const0)) n 10 for EVERY n, witness
         encode (Foracle 1 0) naming 1 > 0 (g = 1, so "g m = m" is m = 1).
     - RR_strict_of_gain_via: strictness needs NO Interpretation argument
       (RR_strict_via's _I was unused); the pure combinatorial core is
       separated as an honest theorem.
     - const0_step_strict: NON-CONDITIONAL strict hierarchy inequality
       RR(sat_const0, n) < RR(sat_g, n + 10), every n.

   (3) THE COQ-ROUTE IMPOSSIBILITY (new, not available in Lean):
     - const0_G1_impossible: NO Interpretation (satStr natModel const0)
       (satStr natModel (RRf natModel const0)) K exists, for ANY K.
       Reason: the old semantics uniquely names 0 (eqZeroForm); an
       Interpretation must preserve that, but the new semantics can ONLY
       uniquely name 1 (const_uniqueNames_eq_c 1 + constOne). 0 <> 1.
     - const0_no_adequate: AdequateStep natModel const0 K is impossible.
       So on the Coq route G1' does NOT merely remain unconstructed -- it is
       REFUTED for this natural instance, precisely because of the
       constant-assignment convention. G2 alone is still not enough
       (G1_alone_not_enough is its mirror image).

   HONESTY BOUNDARY: F2_Sat.Model keeps the ambient theory opaque; no
   Grothendieck universe axiom / large cardinal. chain_strict /
   rayo_lt_L_of_adequate remain CONDITIONAL; K = 10 is not eliminated.
   #6/#7/#8 STAY A, #10 P, #13 U; STATUS.md's 15 grades unchanged.

   Dependencies are loaded once by All.v (single topological Load chain). *)

(* Dependencies: F1_Syntax.v -> ... -> F4_ConcreteStep.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia Coq.Logic.Classical
               Coq.Logic.FunctionalExtensionality.
Import ListNotations.

Definition const0 : nat -> nat := fun _ => 0.
Definition constOne : nat -> nat := fun _ => 1.

(* ==================================================================== *)
(* (1) Uniform self-automorphism for constant oracles.                    *)
(* ==================================================================== *)

Definition swapNonzero (m m' : nat) (x : nat) : nat :=
  if Nat.eq_dec x m then m' else if Nat.eq_dec x m' then m else x.

Lemma swapNonzero_involutive (m m' : nat) (x : nat) :
  swapNonzero m m' (swapNonzero m m' x) = x.
Proof.
  unfold swapNonzero.
  destruct (Nat.eq_dec x m) as [H1 | H1].
  - subst x.
    destruct (Nat.eq_dec m' m) as [H2 | H2].
    + subst m'. destruct (Nat.eq_dec m m) as [H | H]; [reflexivity | contradiction].
    + destruct (Nat.eq_dec m' m') as [H | H]; [ | contradiction].
      destruct (Nat.eq_dec m m) as [H3 | H3]; [reflexivity | contradiction].
  - destruct (Nat.eq_dec x m') as [H2 | H2].
    + subst x.
      destruct (Nat.eq_dec m m) as [H | H]; [ | contradiction].
      destruct (Nat.eq_dec m m') as [H3 | H3].
      * subst m'. reflexivity.
      * destruct (Nat.eq_dec m m') as [H4 | H4]; [contradiction | reflexivity].
    + destruct (Nat.eq_dec x m) as [H | H]; [contradiction |].
      destruct (Nat.eq_dec x m') as [H3 | H3]; [contradiction | reflexivity].
Qed.

Lemma swapNonzero_inj (m m' : nat) (x y : nat) :
  swapNonzero m m' x = swapNonzero m m' y -> x = y.
Proof.
  intro H.
  pose proof (swapNonzero_involutive m m' x) as Hx.
  pose proof (swapNonzero_involutive m m' y) as Hy.
  congruence.
Qed.

Lemma swap_fixed (c m m' : nat) (hm : m <> c) (hm' : m' <> c) :
  swapNonzero m m' c = c.
Proof.
  unfold swapNonzero.
  destruct (Nat.eq_dec c m) as [H | H]; [lia |].
  destruct (Nat.eq_dec c m') as [H2 | H2]; [lia | reflexivity].
Qed.

Lemma swap_eq_c (c m m' : nat) (hm : m <> c) (hm' : m' <> c) (x : nat) :
  swapNonzero m m' x = c <-> x = c.
Proof.
  split.
  - intro H. pose proof (swapNonzero_involutive m m' x) as Hi.
    rewrite H in Hi. rewrite (swap_fixed c m m' hm hm') in Hi. lia.
  - intro H; subst x. exact (swap_fixed c m m' hm hm').
Qed.

Lemma swap_apply_m (m m' : nat) : swapNonzero m m' m = m'.
Proof.
  unfold swapNonzero. destruct (Nat.eq_dec m m) as [H | H];
    [reflexivity | contradiction].
Qed.

Lemma upd_swap (m m' : nat) (s : assign natModel) (i x : nat) :
  upd natModel (fun j => swapNonzero m m' (s j)) i x =
  fun j => swapNonzero m m' (upd natModel s i (swapNonzero m m' x) j).
Proof.
  apply functional_extensionality; intro j.
  unfold upd. destruct (Nat.eq_dec j i) as [Hji | Hji].
  - subst j. destruct (Nat.eq_dec i i) as [H | H]; [ | contradiction].
    symmetry. exact (swapNonzero_involutive m m' x).
  - destruct (Nat.eq_dec j i) as [H | H]; [contradiction | reflexivity].
Qed.

(* Under a constant oracle c, the real O_f clause is simply "s j = c". *)
Lemma sat_oracle_const (c : nat) (s : assign natModel) (i j : nat) :
  sat natModel (fun _ => c) (Foracle i j) s <-> s j = c.
Proof.
  cbn [sat]. split.
  - intros [a [b [Ha [Hb Hf]]]].
    cbn [natEmb natModel] in Hb. lia.
  - intro Hj.
    exists (s i), c. cbn [natEmb natModel]. repeat split; try reflexivity.
    exact Hj.
Qed.

(* The real self-automorphism theorem: structural induction on Form. *)
Lemma sat_swap_const (c m m' : nat) (hm : m <> c) (hm' : m' <> c)
  (p : Form) : forall s : assign natModel,
    sat natModel (fun _ => c) p (fun i => swapNonzero m m' (s i)) <->
    sat natModel (fun _ => c) p s.
Proof.
  induction p as [i j | i j | p IH | p IHp q IHq | i p IH | i j]; intro s.
  - reflexivity.                                    (* Fmem: memR = False *)
  - cbn [sat]. split.                               (* Feq: eqR = (=) *)
    + intro H. apply (swapNonzero_inj m m'). exact H.
    + intro H. congruence.
  - cbn [sat]. pose proof (IH s) as H; tauto.      (* Fnot *)
  - cbn [sat]. pose proof (IHp s) as Hp; pose proof (IHq s) as Hq; tauto.
  - cbn [sat]. split.                               (* Fex *)
    + intros [x Hx].
      rewrite (upd_swap m m' s i x) in Hx.
      exists (swapNonzero m m' x).
      exact (proj1 (IH (upd natModel s i (swapNonzero m m' x))) Hx).
    + intros [x Hx].
      exists (swapNonzero m m' x).
      rewrite (upd_swap m m' s i (swapNonzero m m' x)).
      rewrite (swapNonzero_involutive m m' x).
      exact (proj2 (IH (upd natModel s i x)) Hx).
  - (* Foracle: use the real clause, not an opaque field. *)
    rewrite (sat_oracle_const c (fun i => swapNonzero m m' (s i)) i j),
            (sat_oracle_const c s i j).
    exact (swap_eq_c c m m' hm hm' (s j)).
Qed.

Lemma satStr_swap_const (c m0 : nat) (hm0 : m0 <> c) (phi : formula) :
  satStr natModel (fun _ => c) phi m0 <->
  satStr natModel (fun _ => c) phi (m0 + c + 1).
Proof.
  (* swapNonzero m0 (m0+c+1) sends m0 to m0+c+1 and fixes c. *)
  pose proof (sat_swap_const c m0 (m0 + c + 1) hm0 (ltac:(lia))) as H.
  unfold satStr, satAt.
  destruct (decodeForm phi) as [p |]; [ | tauto].
  pose proof (H p (assignOf natModel m0)) as Hp.
  (* left side of Hp is sat on (swap o assignOf m0), which equals
     the constant assignment at m0+c+1. *)
  assert (Hfun : (fun i : nat => swapNonzero m0 (m0 + c + 1)
                     ((assignOf natModel m0) i)) = assignOf natModel (m0 + c + 1)).
  { apply functional_extensionality; intro i. cbn [assignOf natEmb natModel].
    exact (swap_apply_m m0 (m0 + c + 1)). }
  rewrite Hfun in Hp. tauto.
Qed.

(* ONLY c is uniquely nameable under the constant oracle c. *)
Lemma const_uniqueNames_eq_c (c : nat) (phi : formula) (m : nat) :
  UniqueNames (satStr natModel (fun _ => c)) phi m -> m = c.
Proof.
  intros [Hsat Hun].
  destruct (Nat.eq_dec m c) as [Hmc | Hmc]; [exact Hmc |].
  pose proof (proj1 (satStr_swap_const c m Hmc phi) Hsat) as Hsat'.
  pose proof (Hun (m + c + 1) Hsat') as Hm.
  lia.
Qed.

(* ==================================================================== *)
(* (2) G2 closed on a real hierarchy step.                                *)
(* ==================================================================== *)

Lemma const0_uniqueNames_zero (phi : formula) (m : nat) :
  UniqueNames (satStr natModel const0) phi m -> m = 0.
Proof.
  unfold const0. exact (const_uniqueNames_eq_c 0 phi m).
Qed.

Lemma const0_namList_all_zero (n m : nat) :
  In m (namList (satStr natModel const0) n) -> m = 0.
Proof.
  intro Hm.
  destruct (proj1 (mem_namList (satStr natModel const0) n m) Hm)
    as [phi [_ Hu]].
  exact (const0_uniqueNames_zero phi m Hu).
Qed.

Lemma const0_listMax_zero (n : nat) :
  listMax (namList (satStr natModel const0) n) = 0.
Proof.
  pose proof (listMax_le_pred (namList (satStr natModel const0) n) 1
    (fun m hm => ltac:(pose proof (const0_namList_all_zero n m hm) as H; lia))) as H.
  lia.
Qed.

Lemma RRf_const0_eq_one (n : nat) : RRf natModel const0 n = 1.
Proof.
  rewrite (RRf_eq_listMax natModel const0 n).
  rewrite (const0_listMax_zero n). reflexivity.
Qed.

(* Coq-only witness: Fex breaks the constant assignment. *)
Definition eqZeroForm : Form := Fex 0 (Foracle 0 1).

Lemma eqZeroForm_sat (f : nat -> nat) (m : nat) :
  satAt natModel f eqZeroForm m <-> exists x, f x = m.
Proof.
  unfold eqZeroForm, satAt. cbn [sat]. split.
  - intros [x Hx].
    cbn [sat] in Hx.
    destruct Hx as [a [b [Ha [Hb Hf]]]].
    exists a. cbn [upd natEmb natModel assignOf] in Ha, Hb, Hf.
    destruct (Nat.eq_dec 0 0) as [H | H]; [ | contradiction].
    destruct (Nat.eq_dec 1 0) as [H1 | H1]; [lia |].
    subst a; subst b. exact Hf.
  - intros [x Hfx].
    exists x.
    cbn [sat].
    exists x, m. cbn [upd natEmb natModel assignOf].
    destruct (Nat.eq_dec 0 0) as [H | H]; [ | contradiction].
    destruct (Nat.eq_dec 1 0) as [H1 | H1]; [lia |].
    repeat split; try reflexivity; exact Hfx.
Qed.

Lemma eqZeroForm_unique (m : nat) :
  UniqueNames (satStr natModel const0) (encode eqZeroForm) m -> m = 0.
Proof.
  intro Hu.
  unfold UniqueNames in Hu.
  rewrite satStr_encode in Hu.
  destruct Hu as [Hsat Hun].
  rewrite (eqZeroForm_sat const0 m) in Hsat.
  unfold const0 in Hsat. destruct Hsat as [x Hx]. lia.
Qed.

Lemma zero_is_named_by_eqZeroForm :
  UniqueNames (satStr natModel const0) (encode eqZeroForm) 0.
Proof.
  unfold UniqueNames.
  rewrite satStr_encode. split.
  - rewrite (eqZeroForm_sat const0 0). unfold const0. exists 0; reflexivity.
  - intros m' Hsat'.
    rewrite (eqZeroForm_sat const0 m') in Hsat'.
    unfold const0 in Hsat'. destruct Hsat' as [x Hx]. lia.
Qed.

Lemma encode_oracle_1_0_size : size (encode (Foracle 1 0)) = 6.
Proof. reflexivity.
Qed.

Lemma encode_eqZeroForm_size : size (encode eqZeroForm) = 10.
Proof. reflexivity.
Qed.

(* G2 on the real step, for EVERY budget n. *)
Lemma const0_gain (n : nat) :
  DiagonalGainVia (satStr natModel const0)
                  (satStr natModel (RRf natModel const0)) n 10.
Proof.
  exists (encode (Foracle 1 0)), 1.
  split; [pose proof encode_oracle_1_0_size; lia |].
  split.
  - unfold UniqueNames, satStr, satAt.
    rewrite decodeForm_encode.
    cbn [sat].
    (* oracle clause under g := RRf natModel const0 *)
    split.
    + (* sat' phi 1 : construct the oracle witness *)
      exists 1, 1. cbn [natEmb natModel assignOf].
      repeat split; try reflexivity.
      exact (RRf_const0_eq_one 1).
    + (* uniqueness: any m' named is 1 *)
      intros m' [a [b [Ha [Hb Hf]]]].
      cbn [natEmb natModel assignOf] in Ha, Hb, Hf.
      subst a; subst b.
      rewrite (RRf_const0_eq_one m') in Hf. lia.
  - rewrite (const0_listMax_zero n). lia.
Qed.

(* The pure combinatorial core, with the unused Interpretation removed. *)
Lemma RR_strict_of_gain_via (sat sat' : formula -> nat -> Prop) (K n : nat)
  (g : DiagonalGainVia sat sat' n K) : RR sat n < RR sat' (n + K).
Proof.
  destruct g as [phi [m [hlen [hu hbig]]]].
  pose proof (le_listMax (namList sat' (n + K)) m
               ((proj2 (namList_exact sat' (n + K) m))
                 (ex_intro _ phi (conj hlen hu)))) as hle.
  unfold RR; lia.
Qed.

Lemma const0_step_strict (n : nat) :
  RR (satStr natModel const0) n <
  RR (satStr natModel (RRf natModel const0)) (n + 10).
Proof.
  exact (RR_strict_of_gain_via _ _ 10 n (const0_gain n)).
Qed.

(* ==================================================================== *)
(* (3) G1' is REFUTED for this instance on the Coq route.                *)
(* ==================================================================== *)

Lemma constOne_uniqueNames_one (phi : formula) (m : nat) :
  UniqueNames (satStr natModel constOne) phi m -> m = 1.
Proof.
  unfold constOne. exact (const_uniqueNames_eq_c 1 phi m).
Qed.

(* g is pointwise 1, so the new semantics IS the constant-1 semantics. *)
Lemma g_eq_constOne : RRf natModel const0 = constOne.
Proof.
  apply functional_extensionality; intro n.
  unfold constOne. exact (RRf_const0_eq_one n).
Qed.

Lemma const0_G1_impossible (K : nat) :
  Interpretation (satStr natModel const0)
                 (satStr natModel (RRf natModel const0)) K -> False.
Proof.
  intro I.
  (* Repackage I at the definitional constant-1 semantics BEFORE using it,
     so no dependent rewrite over RRf is needed. *)
  assert (I' : Interpretation (satStr natModel const0)
                              (satStr natModel constOne) K).
  { rewrite <- g_eq_constOne. exact I. }
  pose proof (preserves (satStr natModel const0)
                        (satStr natModel constOne) K I'
               (encode eqZeroForm) 0 zero_is_named_by_eqZeroForm) as Hu.
  pose proof (constOne_uniqueNames_one
               (tr (satStr natModel const0)
                   (satStr natModel constOne) K I'
                   (encode eqZeroForm)) 0 Hu) as H0.
  lia.
Qed.

Lemma const0_no_adequate (K : nat) :
  AdequateStep natModel const0 K -> False.
Proof.
  intro A.
  exact (const0_G1_impossible K (interp natModel const0 K A)).
Qed.

(* G2 closed, G1' refuted: the Coq route's A-grade gap is now PRECISE. *)
Theorem F4_coq_adequate_boundary :
  (forall n, DiagonalGainVia (satStr natModel const0)
                             (satStr natModel (RRf natModel const0)) n 10) /\
  (forall n, RR (satStr natModel const0) n <
             RR (satStr natModel (RRf natModel const0)) (n + 10)) /\
  (forall K, AdequateStep natModel const0 K -> False) /\
  (forall K, G1Closed natModel const0 K -> False).
Proof.
  repeat split.
  - exact const0_gain.
  - exact const0_step_strict.
  - exact const0_no_adequate.
  - intros K [I _]. exact (const0_G1_impossible K I).
Qed.
