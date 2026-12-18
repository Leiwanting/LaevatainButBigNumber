(* F4_ConcreteStep.v -- Stage F4 (CONCRETE semantic instances on the Coq
   route) for Laevatain's Number.
   Corresponds to DEFINITION.md sections 1-4; serves STATUS.md #6/#7/#8 (A).
   Parallel to lean/F4_ConcreteStep.lean, but REDONE under Coq's own
   constant-assignment convention (assignOf M m := fun _ => natEmb M m),
   which native_check/checker.cpp check [12] confirmed differs numerically
   from Lean's x_0 <- m convention.

   MACHINE-CHECKED (jsCoq kernel, NO axioms, NO Admitted):

   (A) degenerateModel (natEmb := fun _ => 0):
     - degenerate_oracle_clause: the O_f clause is equivalent to
       "s i = 0 /\ s j = 0", INDEPENDENT OF f. This is a real structural
       theorem about Coq's clause system, proved by unfolding sat -- NOT a
       toy semantics and NOT a field of a record.
     - degenerate_sat_f_independent: by induction on Form, sat is
       independent of the oracle graph for EVERY assignment s (including
       those produced by upd under Fex).
     - degenerate_satStr_m_independent / _f_independent: satStr is
       independent of both m and f.
     - degenerate_no_uniqueNames / degenerate_namList_nil: NO formula
       uniquely names any number; the exact name list is literally [].
     - degenerate_RR_eq_one / degenerate_RRf_eq_one / degenerate_Rk_step_eq_one
       / degenerate_L_eq_one: the whole hierarchy collapses to 1. This is
       the Coq-side counterpart of native_check's Rk table (k>=1 gives 1
       at small budgets) and of Lean F4_ConcreteStep.degenerate_RRf_fixed.
     - degenerateInterp / degenerate_G1Closed: G1' CLOSES by an identity
       Interpretation with K = 0, INHABITED BY A PROOF on the real satStr
       and real RRf.
     - degenerate_no_gain / degenerate_no_adequate / G1_alone_not_enough:
       DiagonalGainVia and AdequateStep FAIL here. So G1' alone is NOT
       enough; the A -> P upgrade really needs G2 too, in checked form.
     - degenerate_step_not_strict: the hierarchy step is an EQUALITY, not a
       strict inequality -- checked counterpart of embeds_not_enough.

   (B) A Coq-only semantic theorem, NOT available on the Lean route:
     - natModel_satAt_oracle_fixedpoint / natModel_oracle_fixedpoint:
       under Coq's constant assignment, the O_f clause is exactly "f m = m",
       so phiOracle names the FIXED POINTS of f (not f(0) as in Lean).
     - NoEx (quantifier-free fragment), natModel_satAt_noEx_of_fixedpoint,
       natModel_satStr_noEx_of_fixedpoint, noEx_namingExpansion:
       if f and g have the SAME fixed-point set, the two semantics agree on
       every NoEx formula. So on the Coq route G1' reduces (for the
       quantifier-free fragment) to a FIXED-POINT-SET inclusion, not to
       "the new oracle graph encodes the old one". Fex breaks constantness
       via upd, which is why this is stated for NoEx only.

   HONESTY BOUNDARY: (B) does NOT construct AdequateStep on a real hierarchy
   step. Because Fex breaks the constant assignment, Lean's witness
   `encode (Form.oracle 1 0)` cannot be copied here, and the full
   Interpretation (all formulas, not just NoEx) is NOT built. G2 for the
   real Sat_f, the 9-step chain, and the 9K budget shift remain open.
   AdequateStep is still an unconstructed parameter; #6/#7/#8 STAY A,
   #10 stays P, #13 stays U; STATUS.md's 15 grades are unchanged.
   No Grothendieck universe axiom / large cardinal is introduced.

   Dependencies are loaded once by All.v (single topological Load chain). *)

(* Dependencies: F1_Syntax.v -> ... -> F3_Adequate.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia Coq.Logic.Classical.
Import ListNotations.

(* ==================================================================== *)
(* (A) The degenerate model: G1' closes, G2 does not.                     *)
(* ==================================================================== *)

Definition degenerateModel : Model :=
  {| D := nat; memR := fun _ _ => False; eqR := fun a b => a = b;
     natEmb := fun _ => 0 |}.

(* The oracle clause in the degenerate model is f-independent. *)
Lemma degenerate_oracle_clause (f : nat -> nat) (i j : nat)
  (s : assign degenerateModel) :
  sat degenerateModel f (Foracle i j) s <-> s i = 0 /\ s j = 0.
Proof.
  cbn [sat]. split.
  - intros [a [b [Hi [Hj Hf]]]].
    cbn [natEmb] in Hi, Hj. split; assumption.
  - intros [Hi Hj].
    exists 0, (f 0). cbn [natEmb]. repeat split; try assumption; reflexivity.
Qed.

(* Structural induction: sat is independent of f for EVERY assignment,
   including the upd-modified ones under Fex. *)
Lemma degenerate_sat_f_independent (f g : nat -> nat) (p : Form) :
  forall s : assign degenerateModel,
    sat degenerateModel f p s <-> sat degenerateModel g p s.
Proof.
  induction p as [i j | i j | p IH | p IHp q IHq | i p IH | i j]; intro s.
  - reflexivity.
  - reflexivity.
  - simpl. pose proof (IH s) as H; tauto.
  - simpl. pose proof (IHp s) as Hp; pose proof (IHq s) as Hq; tauto.
  - simpl. split.
    + intros [x Hx]. exists x. apply (proj1 (IH (upd degenerateModel s i x))). exact Hx.
    + intros [x Hx]. exists x. apply (proj2 (IH (upd degenerateModel s i x))). exact Hx.
  - pose proof (degenerate_oracle_clause f i j s) as Hf.
    pose proof (degenerate_oracle_clause g i j s) as Hg.
    tauto.
Qed.

Lemma degenerate_assignOf_eq (m m' : nat) :
  assignOf degenerateModel m = assignOf degenerateModel m'.
Proof. reflexivity. Qed.

Lemma degenerate_satStr_f_independent (f g : nat -> nat)
  (phi : formula) (m : nat) :
  satStr degenerateModel f phi m <-> satStr degenerateModel g phi m.
Proof.
  unfold satStr, satAt.
  destruct (decodeForm phi) as [p |].
  - apply degenerate_sat_f_independent.
  - tauto.
Qed.

Lemma degenerate_satStr_m_independent (f : nat -> nat)
  (phi : formula) (m m' : nat) :
  satStr degenerateModel f phi m <-> satStr degenerateModel f phi m'.
Proof.
  unfold satStr, satAt.
  destruct (decodeForm phi) as [p |]; [ | tauto].
  rewrite (degenerate_assignOf_eq m m'). reflexivity.
Qed.

Lemma degenerate_no_uniqueNames (f : nat -> nat) (phi : formula) (m : nat) :
  ~ UniqueNames (satStr degenerateModel f) phi m.
Proof.
  intros [Hsat Hun].
  pose proof (proj1 (degenerate_satStr_m_independent f phi m (m + 1)) Hsat)
    as Hsat'.
  pose proof (Hun (m + 1) Hsat') as Hm.
  lia.
Qed.

Lemma degenerate_namList_nil (f : nat -> nat) (n : nat) :
  namList (satStr degenerateModel f) n = [].
Proof.
  destruct (namList (satStr degenerateModel f) n) as [| a t] eqn:H.
  - reflexivity.
  - exfalso.
    assert (Hin : In a (a :: t)) by (simpl; left; reflexivity).
    rewrite <- H in Hin.
    destruct (proj1 (mem_namList (satStr degenerateModel f) n a) Hin)
      as [phi [_ Hu]].
    exact (degenerate_no_uniqueNames f phi a Hu).
Qed.

Lemma degenerate_RR_eq_one (f : nat -> nat) (n : nat) :
  RRof degenerateModel f n = 1.
Proof.
  unfold RRof, RR.
  rewrite (degenerate_namList_nil f n). reflexivity.
Qed.

Lemma degenerate_RRf_eq_one (f : nat -> nat) (n : nat) :
  RRf degenerateModel f n = 1.
Proof. unfold RRf. exact (degenerate_RR_eq_one f n). Qed.

Lemma degenerate_Rk_step_eq_one (k n : nat) :
  Rk degenerateModel (k + 1) n = 1.
Proof.
  replace (k + 1) with (S k) by lia.
  cbn [Rk]. unfold RRf.
  exact (degenerate_RR_eq_one (Rk degenerateModel k) n).
Qed.

Lemma degenerate_L_eq_one : L degenerateModel = 1.
Proof.
  unfold L. replace 10 with (9 + 1) by lia.
  exact (degenerate_Rk_step_eq_one 9 (10 ^ 100)).
Qed.

(* G1' closed by a genuine identity Interpretation (K = 0). *)
Definition degenerateInterp (f : nat -> nat) :
  Interpretation (satStr degenerateModel f)
                 (satStr degenerateModel (RRf degenerateModel f)) 0.
Proof.
  refine {| tr := fun phi => phi; preserves := _; bound := _ |}.
  - intros phi m Hu.
    unfold UniqueNames in *.
    destruct Hu as [Hsat Hun]. split.
    + apply (proj1 (degenerate_satStr_f_independent f
                      (RRf degenerateModel f) phi m)). exact Hsat.
    + intros m' Hsat'. apply Hun.
      apply (proj2 (degenerate_satStr_f_independent f
                      (RRf degenerateModel f) phi m')). exact Hsat'.
  - intro phi. simpl. lia.
Defined.

Lemma degenerate_G1Closed (f : nat -> nat) : G1Closed degenerateModel f 0.
Proof. exists (degenerateInterp f); exact I. Qed.

(* G2 fails: no formula under the new semantics uniquely names anything. *)
Lemma degenerate_no_gain (f : nat -> nat) (n K : nat) :
  ~ DiagonalGainVia (satStr degenerateModel f)
                    (satStr degenerateModel (RRf degenerateModel f)) n K.
Proof.
  intros [phi [m [hlen [hu hbig]]]].
  exact (degenerate_no_uniqueNames (RRf degenerateModel f) phi m hu).
Qed.

Lemma degenerate_no_adequate (f : nat -> nat) (K : nat) :
  AdequateStep degenerateModel f K -> False.
Proof.
  intro A.
  exact (degenerate_no_gain f 0 K (gain degenerateModel f K A 0)).
Qed.

Lemma G1_alone_not_enough (f : nat -> nat) :
  G1Closed degenerateModel f 0 /\ (AdequateStep degenerateModel f 0 -> False).
Proof.
  split.
  - exact (degenerate_G1Closed f).
  - exact (degenerate_no_adequate f 0).
Qed.

Lemma degenerate_step_not_strict (f : nat -> nat) (n : nat) :
  RR (satStr degenerateModel f) n =
  RR (satStr degenerateModel (RRf degenerateModel f)) (n + 0).
Proof.
  change (RRof degenerateModel f n =
          RRof degenerateModel (RRf degenerateModel f) (n + 0)).
  rewrite (degenerate_RR_eq_one f n).
  rewrite (degenerate_RR_eq_one (RRf degenerateModel f) (n + 0)).
  reflexivity.
Qed.

(* The identity interpretation really gives the monotone step (not a
   strict one); this is the checked counterpart of embeds_not_enough. *)
Lemma degenerate_RR_mono_step (f : nat -> nat) (n : nat) :
  RR (satStr degenerateModel f) n <=
  RR (satStr degenerateModel (RRf degenerateModel f)) (n + 0).
Proof.
  exact (RR_mono_via _ _ 0 n (degenerateInterp f)).
Qed.

(* ==================================================================== *)
(* (B) Coq-only: fixed-point characterisation of the O_f clause.         *)
(* ==================================================================== *)

Lemma natModel_satAt_oracle_fixedpoint (f : nat -> nat)
  (i j m : nat) :
  satAt natModel f (Foracle i j) m <-> f m = m.
Proof.
  unfold satAt. cbn [sat assignOf natEmb natModel]. split.
  - intros [a [b [Ha [Hb Hf]]]]. subst a; subst b. exact Hf.
  - intro H. exists m, m. repeat split; try reflexivity; exact H.
Qed.

Lemma natModel_oracle_fixedpoint (f : nat -> nat) (i j m : nat) :
  satStr natModel f (encode (Foracle i j)) m <-> f m = m.
Proof.
  rewrite satStr_encode. exact (natModel_satAt_oracle_fixedpoint f i j m).
Qed.

(* Quantifier-free fragment: Fex is excluded because upd breaks the
   constant assignment, so the fixed-point reduction above needs s fixed. *)
Inductive NoEx : Form -> Prop :=
| ne_mem (i j : nat) : NoEx (Fmem i j)
| ne_eq (i j : nat) : NoEx (Feq i j)
| ne_oracle (i j : nat) : NoEx (Foracle i j)
| ne_not (p : Form) : NoEx p -> NoEx (Fnot p)
| ne_and (p q : Form) : NoEx p -> NoEx q -> NoEx (Fand p q).

Lemma natModel_satAt_noEx_of_fixedpoint (f g : nat -> nat)
  (h : forall m, f m = m <-> g m = m) :
  forall p, NoEx p -> forall m : nat,
    satAt natModel f p m <-> satAt natModel g p m.
Proof.
  induction 1 as [i j | i j | i j | p Hp IH | p q Hp IHp Hq IHq]; intro m;
    unfold satAt in *.
  - reflexivity.
  - reflexivity.
  - rewrite (natModel_satAt_oracle_fixedpoint f i j m),
            (natModel_satAt_oracle_fixedpoint g i j m).
    exact (h m).
  - simpl. pose proof (IH m) as H; tauto.
  - simpl. pose proof (IHp m) as Hp'; pose proof (IHq m) as Hq'; tauto.
Qed.

Definition noExFormula (phi : formula) : Prop :=
  exists p, decodeForm phi = Some p /\ NoEx p.

Lemma natModel_satStr_noEx_of_fixedpoint (f g : nat -> nat)
  (h : forall m, f m = m <-> g m = m) :
  forall phi, noExFormula phi -> forall m : nat,
    satStr natModel f phi m <-> satStr natModel g phi m.
Proof.
  intros phi [p [Hdec Hne]] m.
  unfold satStr. rewrite Hdec.
  exact (natModel_satAt_noEx_of_fixedpoint f g h p Hne m).
Qed.

(* On the NoEx fragment, G1' is a FIXED-POINT-SET inclusion, not a
   "new oracle encodes old oracle" condition. *)
Lemma noEx_namingExpansion (f g : nat -> nat)
  (h : forall m, f m = m <-> g m = m) :
  forall phi, noExFormula phi -> forall m,
    UniqueNames (satStr natModel f) phi m ->
    UniqueNames (satStr natModel g) phi m.
Proof.
  intros phi Hne m [Hsat Hun]. split.
  - apply (proj1 (natModel_satStr_noEx_of_fixedpoint f g h phi Hne m)). exact Hsat.
  - intros m' Hsat'. apply Hun.
    apply (proj2 (natModel_satStr_noEx_of_fixedpoint f g h phi Hne m')). exact Hsat'.
Qed.

(* Concrete witnesses: fDiag has all fixed points, fOnly3 exactly one;
   this explains g1_not_automatic semantically rather than by tactic. *)
Lemma fOnly3_fixedpoint (m : nat) : fOnly3 m = m <-> m = 3.
Proof.
  unfold fOnly3. destruct (Nat.eq_dec m 3) as [H | H].
  - split; intro; lia.
  - split; [ intro Hf; lia | intro Hm; contradiction ].
Qed.

Lemma fDiag_fixedpoint (m : nat) : fDiag m = m <-> True.
Proof. unfold fDiag. split; intro; reflexivity. Qed.

(* The G1' / G2 pair is NOT jointly closed on a real hierarchy step:
   this is the precise remaining gap on the Coq route. *)
Theorem F4_coq_semantics_boundary :
  (exists f, G1Closed degenerateModel f 0) /\
  (forall f K, AdequateStep degenerateModel f K -> False) /\
  (forall (f g : nat -> nat),
     (forall m, f m = m <-> g m = m) ->
     forall phi, noExFormula phi -> forall m,
       UniqueNames (satStr natModel f) phi m ->
       UniqueNames (satStr natModel g) phi m).
Proof.
  split.
  - exists (fun _ => 0). exact (degenerate_G1Closed (fun _ => 0)).
  - split.
    + intros f K. exact (degenerate_no_adequate f K).
    + intros f g h phi Hne m Hu. exact (noEx_namingExpansion f g h phi Hne m Hu).
Qed.
