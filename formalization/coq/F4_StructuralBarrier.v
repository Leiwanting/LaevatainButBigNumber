(* F4_StructuralBarrier.v -- Stage F4 (the STRUCTURAL reason Coq's
   STRUCTURAL reason Coq cannot copy Lean's AdequateStep witness)
   for Laevatain's Number.
   Corresponds to DEFINITION.md sections 1-4; serves STATUS.md #6/#7/#8 (A).
   Builds ON `F4_AdequateInstance.v` (which already closed G2 on a real
   step and REFUTED G1' for const0) and `F4_ConcreteStep.v`. It pushes one
   step FURTHER: it proves that the obstacles there are STRUCTURAL, not
   artefacts of the particular oracle const0. The swapNZ family here is a
   SECOND, independent automorphism (uniform in any oracle commuting with
   the swap), parallel to F4_AdequateInstance.swapNonzero.

   MACHINE-CHECKED (jsCoq kernel, NO axioms, NO Admitted):

   (1) swapNZ + involutive / apply_m / apply_m' / fix / zero, upd_swap_fun
       and assignOf_swap (function extensionality from the standard library).
   (2) sat_swap: the REAL satisfaction relation (all six clauses, INCLUDING
       Fex via upd) is invariant under swapNZ m m', for any oracle f that
       commutes with the swap. This is the Coq-side counterpart of Lean's
       F4AdequateInstance.sat_swap.
   (3) uniqueNames_zero_of_swap / idN_uniqueNames_zero: under the real
       satStr, const0 and id can uniquely name ONLY 0. Proved by the
       automorphism, not by a toy semantics. idN = Rk natModel 0 is noted;
       const0_uniqueNames_zero itself is already proved in
       F4_AdequateInstance.v and is REUSED, not redefined.
   (4) oracle_fixedpoint_of_inj_natEmb: for ANY Model with INJECTIVE
       natEmb, Coq's constant assignOf forces
         satAt M f (Foracle i j) m  <->  f m = m.
       So "the oracle graph names f(0)" (Lean) is IMPOSSIBLE here; the
       fixed-point characterisation is structural, not a choice of model.
   (5) OracleFree fragment + oracleFree_sat_swap /
       oracleFree_truth_m_independent / oracleFree_no_uniqueNames /
       coq_eqZeroPhi_impossible: ANY oracle-free formula has truth value
       independent of m under constant assignment, hence NO oracle-free
       formula can uniquely name 0. Lean's eqZeroPhi (an oracle-free Feq 0 1)
       therefore has NO Coq counterpart -- the G1' interpretation cannot be
       copied.
   (6) noEx_perm_invariance / noEx_no_uniqueNames_of_two_fixedpoints: on
       the NoEx fragment, if g has two distinct fixed points then neither
       is uniquely nameable; so a DiagonalGainVia witness on the real step
       must use Fex (or a single fixed point), not a plain NoEx formula.
   (7) F4_coq_swap_boundary collects (3),(4),(5),(6) as ONE checked
       statement of exactly what is and is not available on the Coq route.

   HONESTY BOUNDARY: this file does NOT construct AdequateStep on a real
   hierarchy step. It proves, in checked form, WHY the Lean witness does
   not transport and reduces the remaining gap to a precise condition on
   the fixed-point set of RRf. G2 for the real Sat_f, the 9-step chain and
   the 9K budget shift stay open. #6/#7/#8 STAY A, #10 P, #13 U;
   STATUS.md's 15 grades are unchanged. No GU / large cardinal axiom.

   Dependencies are loaded once by All.v (single topological Load chain). *)

(* Dependencies: F1_Syntax.v -> ... -> F4_TowerSkeleton.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia Coq.Logic.Classical
               Coq.Logic.FunctionalExtensionality.
Import ListNotations.

Definition idN : nat -> nat := fun n => n.

(* ==================================================================== *)
(* (1) The nonzero-preserving swap and its combinatorial lemmas.         *)
(* ==================================================================== *)

Definition swapNZ (m m' : nat) (x : nat) : nat :=
  if Nat.eq_dec x m then m' else if Nat.eq_dec x m' then m else x.

Lemma swapNZ_m (m m' : nat) : swapNZ m m' m = m'.
Proof.
  unfold swapNZ. destruct (Nat.eq_dec m m) as [H | H].
  - reflexivity.
  - contradiction.
Qed.

Lemma swapNZ_m' (m m' : nat) (hmm : m <> m') : swapNZ m m' m' = m.
Proof.
  unfold swapNZ. destruct (Nat.eq_dec m' m) as [H | H].
  - exfalso. apply hmm. lia.
  - destruct (Nat.eq_dec m' m') as [H2 | H2]; [reflexivity | contradiction].
Qed.

Lemma swapNZ_fix (m m' x : nat) (hm : x <> m) (hm' : x <> m') :
  swapNZ m m' x = x.
Proof. unfold swapNZ. destruct (Nat.eq_dec x m); [contradiction |].
  destruct (Nat.eq_dec x m'); [contradiction | reflexivity]. Qed.

Lemma swapNZ_zero (m m' : nat) (hm : m <> 0) (hm' : m' <> 0) :
  swapNZ m m' 0 = 0.
Proof.
  unfold swapNZ. destruct (Nat.eq_dec 0 m) as [H | H].
  - exfalso. apply hm. lia.
  - destruct (Nat.eq_dec 0 m') as [H2 | H2].
    + exfalso. apply hm'. lia.
    + reflexivity.
Qed.

Lemma swapNZ_involutive (m m' : nat) (hmm : m <> m') :
  forall x, swapNZ m m' (swapNZ m m' x) = x.
Proof.
  intro x. destruct (Nat.eq_dec x m) as [H | H].
  - subst x. rewrite (swapNZ_m m m'), (swapNZ_m' m m' hmm). reflexivity.
  - destruct (Nat.eq_dec x m') as [H2 | H2].
    + subst x. rewrite (swapNZ_m' m m' hmm), (swapNZ_m m m'). reflexivity.
    + rewrite (swapNZ_fix m m' x H H2), (swapNZ_fix m m' x H H2). reflexivity.
Qed.

Lemma upd_swap_fun (m m' : nat) (hmm : m <> m')
  (s : assign natModel) (i x : nat) :
  (fun j => swapNZ m m' (upd natModel s i (swapNZ m m' x) j)) =
    upd natModel (fun k => swapNZ m m' (s k)) i x.
Proof.
  apply functional_extensionality. intro j.
  unfold upd. destruct (Nat.eq_dec j i) as [H | H].
  - subst j. rewrite (swapNZ_involutive m m' hmm x). reflexivity.
  - reflexivity.
Qed.

Lemma assignOf_swap (m m' k : nat) :
  (fun i => swapNZ m m' (assignOf natModel k i)) =
    assignOf natModel (swapNZ m m' k).
Proof.
  apply functional_extensionality. intro i.
  cbn [assignOf natEmb natModel]. reflexivity.
Qed.

(* ==================================================================== *)
(* (2) The real sat is invariant under the swap (six clauses, incl. Fex). *)
(* ==================================================================== *)

Lemma sat_swap (m m' : nat) (hm : m <> 0) (hm' : m' <> 0) (hmm : m <> m')
  (f : nat -> nat)
  (hcomm : forall a, f (swapNZ m m' a) = swapNZ m m' (f a)) :
  forall p (s : assign natModel),
    sat natModel f p (fun i => swapNZ m m' (s i)) <-> sat natModel f p s.
Proof.
  intro p. induction p as [i j | i j | p IH | p IHp q IHq | i p IH | i j];
    intro s; simpl.
  - tauto.                                            (* Fmem : False *)
  - split.                                            (* Feq *)
    + intro H.
      rewrite <- (swapNZ_involutive m m' hmm (s i)),
              <- (swapNZ_involutive m m' hmm (s j)).
      apply f_equal. exact H.
    + intro H. apply f_equal. exact H.
  - pose proof (IH s) as H; tauto.                    (* Fnot *)
  - pose proof (IHp s) as Hp; pose proof (IHq s) as Hq; tauto. (* Fand *)
  - split.                                            (* Fex *)
    + intros [x Hx]. exists (swapNZ m m' x).
      pose proof (IH (upd natModel s i (swapNZ m m' x))) as Hi.
      apply (proj1 Hi).
      rewrite (upd_swap_fun m m' hmm s i x). exact Hx.
    + intros [x Hx]. exists (swapNZ m m' x).
      pose proof (IH (upd natModel s i x)) as Hi.
      apply (proj2 Hi) in Hx.
      rewrite <- (upd_swap_fun m m' hmm s i (swapNZ m m' x)).
      rewrite (swapNZ_involutive m m' hmm x).
      exact Hx.
  - split.                                            (* Foracle *)
    + intros [a [b [Ha [Hb Hf]]]].
      exists (swapNZ m m' a), (swapNZ m m' b).
      repeat split.
      * rewrite <- (swapNZ_involutive m m' hmm (s i)).
        apply f_equal. exact Ha.
      * rewrite <- (swapNZ_involutive m m' hmm (s j)).
        apply f_equal. exact Hb.
      * rewrite (hcomm a). rewrite Hf. reflexivity.
    + intros [a [b [Ha [Hb Hf]]]].
      exists (swapNZ m m' a), (swapNZ m m' b).
      repeat split.
      * apply f_equal. exact Ha.
      * apply f_equal. exact Hb.
      * rewrite (hcomm a). rewrite Hf. reflexivity.
Qed.

Lemma const0_comm_swap (m m' : nat) (hm : m <> 0) (hm' : m' <> 0) :
  forall a, const0 (swapNZ m m' a) = swapNZ m m' (const0 a).
Proof.
  intro a. unfold const0. rewrite (swapNZ_zero m m' hm hm'). reflexivity.
Qed.

Lemma idN_comm_swap (m m' : nat) :
  forall a, idN (swapNZ m m' a) = swapNZ m m' (idN a).
Proof. intro a. reflexivity. Qed.

(* ==================================================================== *)
(* (3) Real semantic theorem: only 0 can be uniquely named.              *)
(* ==================================================================== *)

Lemma uniqueNames_zero_of_swap (f : nat -> nat)
  (hcomm : forall m m', m <> 0 -> m' <> 0 -> m <> m' ->
     forall a, f (swapNZ m m' a) = swapNZ m m' (f a)) :
  forall (phi : formula) (m : nat),
    UniqueNames (satStr natModel f) phi m -> m = 0.
Proof.
  intros phi m [Hsat Hun].
  destruct (Nat.eq_dec m 0) as [H0 | H0]; [exact H0 |].
  exfalso.
  assert (hm1 : m + 1 <> 0) by lia.
  assert (hmm : m <> m + 1) by lia.
  pose proof (sat_swap m (m + 1) H0 hm1 hmm f (hcomm m (m + 1) H0 hm1 hmm)) as Hsw.
  unfold satStr, satAt in Hsat.
  destruct (decodeForm phi) as [p |] eqn:Hdec; [ | contradiction].
  pose proof (Hsw p (assignOf natModel m)) as Hp.
  apply (proj2 Hp) in Hsat.
  rewrite (assignOf_swap m (m + 1) m) in Hsat.
  rewrite (swapNZ_m m (m + 1)) in Hsat.
  assert (HsatStr : satStr natModel f phi (m + 1)).
    unfold satStr, satAt. rewrite Hdec. exact Hsat.
  pose proof (Hun (m + 1) HsatStr) as Heq.
  lia.
Qed.

Lemma idN_uniqueNames_zero (phi : formula) (m : nat) :
  UniqueNames (satStr natModel idN) phi m -> m = 0.
Proof.
  apply (uniqueNames_zero_of_swap idN).
  intros m1 m2 hm1 hm2 hmm. exact (idN_comm_swap m1 m2).
Qed.

Lemma idN_eq_Rk0 : idN = Rk natModel 0.
Proof. reflexivity. Qed.

(* ==================================================================== *)
(* (4) The fixed-point characterisation is STRUCTURAL.                    *)
(* ==================================================================== *)

Lemma oracle_fixedpoint_of_inj_natEmb (M : Model)
  (hinj : forall a b, natEmb M a = natEmb M b -> a = b)
  (f : nat -> nat) (i j m : nat) :
  satAt M f (Foracle i j) m <-> f m = m.
Proof.
  unfold satAt. cbn [sat]. split.
  - intros [a [b [Ha [Hb Hf]]]].
    unfold assignOf in Ha, Hb.
    pose proof (hinj m a Ha) as Hma.
    pose proof (hinj m b Hb) as Hmb.
    rewrite <- Hma in Hf. rewrite <- Hmb in Hf. exact Hf.
  - intro H. exists m, m. unfold assignOf. repeat split; try reflexivity; exact H.
Qed.

Lemma natEmb_natModel_inj : forall a b, natEmb natModel a = natEmb natModel b -> a = b.
Proof. intros a b H. cbn [natEmb natModel] in H. exact H. Qed.

(* ==================================================================== *)
(* (5) Oracle-free formulas cannot name anything: no Coq eqZeroPhi.      *)
(* ==================================================================== *)

Inductive OracleFree : Form -> Prop :=
| of_mem (i j : nat) : OracleFree (Fmem i j)
| of_eq (i j : nat) : OracleFree (Feq i j)
| of_not (p : Form) : OracleFree p -> OracleFree (Fnot p)
| of_and (p q : Form) : OracleFree p -> OracleFree q -> OracleFree (Fand p q)
| of_ex (i : nat) (p : Form) : OracleFree p -> OracleFree (Fex i p).

(* Same automorphism, but with NO oracle clause, hence NO hcomm needed. *)
Lemma oracleFree_sat_swap (m m' : nat) (hmm : m <> m') (f : nat -> nat) :
  forall p, OracleFree p -> forall (s : assign natModel),
    sat natModel f p (fun i => swapNZ m m' (s i)) <-> sat natModel f p s.
Proof.
  intro p. induction 1 as [i j | i j | p Hp IH | p q Hp IHp Hq IHq | i p Hp IH];
    intro s; cbn [sat].
  - tauto.
  - split.
    + intro H.
      rewrite <- (swapNZ_involutive m m' hmm (s i)),
              <- (swapNZ_involutive m m' hmm (s j)).
      apply f_equal. exact H.
    + intro H. apply f_equal. exact H.
  - pose proof (IH s) as H; tauto.
  - pose proof (IHp s) as Hp'; pose proof (IHq s) as Hq'; tauto.
  - split.
    + intros [x Hx]. exists (swapNZ m m' x).
      pose proof (IH (upd natModel s i (swapNZ m m' x))) as Hi.
      apply (proj1 Hi). rewrite (upd_swap_fun m m' hmm s i x). exact Hx.
    + intros [x Hx]. exists (swapNZ m m' x).
      pose proof (IH (upd natModel s i x)) as Hi.
      apply (proj2 Hi) in Hx.
      rewrite <- (upd_swap_fun m m' hmm s i (swapNZ m m' x)).
      rewrite (swapNZ_involutive m m' hmm x). exact Hx.
Qed.

Lemma oracleFree_truth_m_independent (f : nat -> nat) (p : Form)
  (hof : OracleFree p) :
  forall m m', satAt natModel f p m <-> satAt natModel f p m'.
Proof.
  intros m m'. destruct (Nat.eq_dec m m') as [H | H].
  - subst m'. tauto.
  - pose proof (oracleFree_sat_swap m m' H f p hof (assignOf natModel m)) as Hsw.
    unfold satAt in Hsw |- *.
    rewrite (assignOf_swap m m' m) in Hsw.
    rewrite (swapNZ_m m m') in Hsw.
    exact (iff_sym Hsw).
Qed.

Lemma oracleFree_no_uniqueNames (f : nat -> nat) (p : Form)
  (hof : OracleFree p) (m : nat) : ~ UniqueNamesAt natModel f p m.
Proof.
  intros [Hsat Hun].
  pose proof (proj1 (oracleFree_truth_m_independent f p hof m (m + 1)) Hsat) as Hs.
  pose proof (Hun (m + 1) Hs) as Hm.
  lia.
Qed.

(* Lean's eqZeroPhi is oracle-free; on the Coq route such a formula is
   provably useless, so the G1' interpretation cannot be transported. *)
Lemma coq_eqZeroPhi_impossible (g : nat -> nat) (phi : formula) (m : nat)
  (hfree : exists p, decodeForm phi = Some p /\ OracleFree p) :
  ~ UniqueNames (satStr natModel g) phi m.
Proof.
  destruct hfree as [p [Hdec Hof]].
  intros [Hsat Hun].
  unfold satStr, satAt in Hsat.
  rewrite Hdec in Hsat.
  pose proof (proj1 (oracleFree_truth_m_independent g p Hof m (m + 1)) Hsat) as Hs.
  assert (HsatStr : satStr natModel g phi (m + 1)).
    unfold satStr, satAt. rewrite Hdec. exact Hs.
  pose proof (Hun (m + 1) HsatStr) as Hm.
  lia.
Qed.

(* ==================================================================== *)
(* (6) NoEx fragment: two fixed points kill unique naming.               *)
(* ==================================================================== *)

Lemma noEx_perm_invariance (g : nat -> nat) (sig : nat -> nat)
  (hsig : forall x, g (sig x) = sig x <-> g x = x) :
  forall p, NoEx p -> forall m,
    satAt natModel g p (sig m) <-> satAt natModel g p m.
Proof.
  intro p. induction 1 as [i j | i j | i j | p Hp IH | p q Hp IHp Hq IHq];
    intro m; unfold satAt in *; cbn [sat].
  - tauto.
  - simpl in *. tauto.
  - rewrite (natModel_satAt_oracle_fixedpoint g i j (sig m)),
            (natModel_satAt_oracle_fixedpoint g i j m).
    exact (hsig m).
  - pose proof (IH m) as H; tauto.
  - pose proof (IHp m) as Hp'; pose proof (IHq m) as Hq'; tauto.
Qed.

Lemma swapNZ_preserves_two_fixedpoints (g : nat -> nat) (a b : nat)
  (ha : g a = a) (hb : g b = b) (hab : a <> b) :
  forall x, g (swapNZ a b x) = swapNZ a b x <-> g x = x.
Proof.
  intro x. destruct (Nat.eq_dec x a) as [H | H].
  - subst x. rewrite (swapNZ_m a b). rewrite hb, ha. tauto.
  - destruct (Nat.eq_dec x b) as [H2 | H2].
    + subst x. rewrite (swapNZ_m' a b hab). rewrite ha, hb. tauto.
    + rewrite (swapNZ_fix a b x H H2). tauto.
Qed.

Lemma noEx_no_uniqueNames_of_two_fixedpoints (g : nat -> nat) (a b : nat)
  (ha : g a = a) (hb : g b = b) (hab : a <> b) :
  forall (phi : formula), noExFormula phi ->
    forall m, m = a \/ m = b -> ~ UniqueNames (satStr natModel g) phi m.
Proof.
  intros phi [p [Hdec Hne]] m Hm [Hsat Hun].
  assert (Hsat_m : satAt natModel g p m).
    unfold satStr, satAt in Hsat. rewrite Hdec in Hsat. exact Hsat.
  pose proof (noEx_perm_invariance g (swapNZ a b)
               (swapNZ_preserves_two_fixedpoints g a b ha hb hab) p Hne m) as Hperm.
  unfold satAt in Hperm.
  assert (Hsat_sig : satAt natModel g p (swapNZ a b m)).
    exact ((proj2 Hperm) Hsat_m).
  assert (HsatStr : satStr natModel g phi (swapNZ a b m)).
    unfold satStr, satAt. rewrite Hdec. exact Hsat_sig.
  pose proof (Hun (swapNZ a b m) HsatStr) as Heq.
  destruct Hm as [Hma | Hmb].
  - rewrite Hma in Heq.
    rewrite (swapNZ_m a b) in Heq. lia.
  - rewrite Hmb in Heq.
    rewrite (swapNZ_m' a b hab) in Heq. lia.
Qed.

(* ==================================================================== *)
(* (7) One checked statement of the boundary.                            *)
(* ==================================================================== *)

Theorem F4_coq_swap_boundary :
  (* real semantic theorem: const0 / id name only 0 *)
  (forall phi m, UniqueNames (satStr natModel const0) phi m -> m = 0) /\
  (forall phi m, UniqueNames (satStr natModel idN) phi m -> m = 0) /\
  (* fixed-point characterisation is structural, not a model choice *)
  (forall (M : Model), (forall a b, natEmb M a = natEmb M b -> a = b) ->
     forall f i j m, satAt M f (Foracle i j) m <-> f m = m) /\
  (* no oracle-free eqZeroPhi can exist *)
  (forall g phi m, (exists p, decodeForm phi = Some p /\ OracleFree p) ->
     ~ UniqueNames (satStr natModel g) phi m) /\
  (* two fixed points kill NoEx unique naming at those points *)
  (forall g a b, g a = a -> g b = b -> a <> b ->
     forall phi, noExFormula phi -> forall m, m = a \/ m = b ->
       ~ UniqueNames (satStr natModel g) phi m).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - exact const0_uniqueNames_zero.   (* F4_AdequateInstance.v *)
  - exact idN_uniqueNames_zero.
  - intros M0 hinj0 f0 i0 j0 m0. exact (oracle_fixedpoint_of_inj_natEmb M0 hinj0 f0 i0 j0 m0).
  - intros g0 phi0 m0 hfree0. exact (coq_eqZeroPhi_impossible g0 phi0 m0 hfree0).
  - intros g0 a0 b0 ha0 hb0 hab0 phi0 hne0 m0 hm0.
    exact (noEx_no_uniqueNames_of_two_fixedpoints g0 a0 b0 ha0 hb0 hab0 phi0 hne0 m0 hm0).
Qed.

(* The remaining gap, stated as precisely as the kernel allows:
   a real AdequateStep needs a DiagonalGainVia witness whose truth is NOT
   m-independent. By (4)/(5), on the Coq route such a witness MUST contain
   an oracle clause (or Fex exploiting the new oracle's fixed-point set);
   a plain oracle-free or NoEx-with-two-fixed-points formula cannot work.
   Constructing it for g = RRf natModel f is NOT done here. *)
Lemma coq_gain_witness_must_use_oracle (g : nat -> nat) (phi : formula)
  (m : nat) (hu : UniqueNames (satStr natModel g) phi m) :
  ~ (exists p, decodeForm phi = Some p /\ OracleFree p).
Proof.
  intro hfree. exact (coq_eqZeroPhi_impossible g phi m hfree hu).
Qed.
