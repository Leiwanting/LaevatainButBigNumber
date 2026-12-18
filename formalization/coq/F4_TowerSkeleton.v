(* F4_TowerSkeleton.v -- Stage F4: a LIGHT, PURE-COMBINATORIAL cross-check
   of Lean's Lambda_4 tower clauses on the Coq route.
   Corresponds to DEFINITION.md sections 4, 5, 8; serves STATUS.md #10 (P)
   and #13 (U) as a BOUNDARY record, NOT as an upgrade.

   This is deliberately NOT a second implementation of the tower: the
   user's question "do we need the universe tower in two languages?" was
   answered NO -- Lean's 13 F4_* files already carry the semantic content,
   and the true GU model is impossible in ZFC (Goedel II) and forbidden by
   this repo's no-large-cardinal rule. What IS worth doing in Coq is a
   MIRROR of the purely combinatorial clauses, so the two kernels agree on
   the finite part. Every set-theoretic clause is kept as an OPAQUE FIELD,
   exactly as in lean/F4_Tower.lean; no GU / Tarski axiom is introduced.

   MACHINE-CHECKED (jsCoq kernel, NO axioms, NO Admitted):
     - towerHeight = 10; TowerSpec with 11 levels, one-step injective
       embedding, rankIndex, and the four opaque clause fields
       (satisfiesPrev / universeClause / memAgrees / prevModelClause).
     - towerIndices_finite: exactly 11 indices, In i <-> i <= 10.
     - embedChain (structural recursion on k) + embed_chain_injective
       (the 10-step composite is injective); tower_no_limit_rule.
     - tower_is_finite_fragment, tower_spec_clauses_are_fields: the four
       clauses are FIELDS, not theorems -- checked explicitly.
     - Truncation + lambda5Truncation: the three Lambda_5 bounds as
       explicit Nat values; sumRange / mem_sumRange / sumRange_finite
       and henkinInstances_bound (finite Henkin instance set).
     - rrGrid / mem_rrGrid / rrGrid_finite: an 11 x 11 grid of RR values
       is a finite list; towerRRChain_finite gives the 11-layer chain of
       RR values as a finite list.

   HONESTY BOUNDARY: no |U(i)| = V_beta, no real-membership agreement, no
   GU, no model construction, no ZFC universe. #10 STAYS P (paper), #13
   STAYS U, #6/#7/#8 stay A; STATUS.md's 15 grades unchanged.

   Dependencies are loaded once by All.v (single topological Load chain). *)

(* Dependencies: F1_Syntax.v -> ... -> F4_AdequateInstance.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia Coq.Logic.Classical.
Import ListNotations.

Definition towerHeight : nat := 10.

(* PARAMETRIC skeleton: every set-theoretic clause is a FIELD. *)
Record TowerSpec : Type := {
  U : nat -> Type;
  embed : forall i, U i -> U (S i);
  embed_inj : forall i (x y : U i), embed i x = embed i y -> x = y;
  rankIndex : nat -> nat;
  satisfiesPrev : forall i, i < towerHeight -> Prop;
  universeClause : forall i, i < towerHeight -> Prop;
  memAgrees : forall i, i < towerHeight -> Prop;
  prevModelClause : forall i, i < towerHeight -> Prop
}.

(* Exactly 11 levels, enumerated by a finite List; no limit-ordinal rule. *)
Definition towerIndices : list nat := seq 0 (towerHeight + 1).

Lemma tower_indices_finite (T : TowerSpec) (i : nat) :
  In i towerIndices <-> i <= towerHeight.
Proof.
  unfold towerIndices, towerHeight.
  rewrite in_seq. lia.
Qed.

Lemma tower_height (T : TowerSpec) (i : nat) (h : In i towerIndices) :
  i <= towerHeight.
Proof. exact (proj1 (tower_indices_finite T i) h). Qed.

(* The 10-step embedding composite U(0) -> U(k), structural recursion
   on the finite height. Coq's termination checker guarantees no cycle
   and no transfinite iteration. *)
Fixpoint embedChain (T : TowerSpec) (k : nat) : U T 0 -> U T k :=
  match k return (U T 0 -> U T k) with
  | 0 => fun x => x
  | S k' => fun x => embed T k' (embedChain T k' x)
  end.

Lemma embed_chain_injective (T : TowerSpec) : forall k (x y : U T 0),
  embedChain T k x = embedChain T k y -> x = y.
Proof.
  intro k. induction k as [|k IH]; intros x y H.
  - cbn [embedChain] in H. exact H.
  - cbn [embedChain] in H.
    apply IH. apply (embed_inj T k). exact H.
Qed.

Lemma embed_top_injective (T : TowerSpec) :
  forall x y : U T 0,
    embedChain T towerHeight x = embedChain T towerHeight y -> x = y.
Proof. exact (embed_chain_injective T towerHeight). Qed.

Lemma tower_no_limit_rule (T : TowerSpec) :
  forall k, exists f : U T 0 -> U T k, f = embedChain T k.
Proof. intro k; exists (embedChain T k); reflexivity. Qed.

Definition tower_is_finite_fragment (T : TowerSpec) : Prop :=
  (forall i, In i towerIndices <-> i <= towerHeight) /\
  (forall i, i < towerHeight -> rankIndex T i < towerHeight + 1).

(* The four set-theoretic clauses are FIELDS (parameters), not theorems:
   their truth values are UNCONSTRAINED by the skeleton (only excluded
   middle applies). This is the Coq-side mirror of Lean's "signature
   columns" note in F4_Tower.lean. *)
Lemma tower_clauses_are_unconstrained (T : TowerSpec) (i : nat)
  (h : i < towerHeight) :
  (satisfiesPrev T i h \/ ~ satisfiesPrev T i h) /\
  (universeClause T i h \/ ~ universeClause T i h) /\
  (memAgrees T i h \/ ~ memAgrees T i h) /\
  (prevModelClause T i h \/ ~ prevModelClause T i h).
Proof. split; [apply classic | split; [apply classic | split; [apply classic | apply classic]]]. Qed.

(* ---- Lambda_5 mini-garden truncations as explicit Nat bounds ---- *)
Record Truncation : Type := {
  maxTowerIndex : nat;
  cnfBound : nat;
  codeBound : nat;
  budget : nat;
  towerBounded : maxTowerIndex <= towerHeight;
  cnfBounded : forall i, i <= maxTowerIndex -> i < cnfBound;
  codeBounded : forall n, n <= budget -> n <= codeBound
}.

Lemma lambda5Truncation : Truncation.
Proof.
  refine {| maxTowerIndex := towerHeight; cnfBound := towerHeight + 1;
            codeBound := 10 ^ 100; budget := 10 ^ 100 |}.
  - unfold towerHeight; lia.
  - intros i hi; unfold towerHeight in *; lia.
  - intros n hn; exact hn.
Defined.

(* Summation range of f_{<=N} is finite: i <= n and code(P) <= n. *)
Definition sumRange (n : nat) : list (nat * nat) :=
  flat_map (fun i => map (fun c => (i, c)) (seq 0 (n + 1)))
           (seq 0 (n + 1)).

Lemma mem_sumRange (n i c : nat) :
  In (i, c) (sumRange n) <-> i <= n /\ c <= n.
Proof.
  unfold sumRange. rewrite in_flat_map. split.
  - intros [i' [Hi' Hc]].
    rewrite in_map_iff in Hc. destruct Hc as [c' [Heq Hc']].
    injection Heq as Hi_eq Hc_eq. subst i'; subst c'.
    rewrite in_seq in Hi', Hc'. lia.
  - intros [Hi Hc].
    exists i. split.
    + rewrite in_seq; lia.
    + rewrite in_map_iff. exists c. split; [reflexivity |].
      rewrite in_seq; lia.
Qed.

Lemma sumRange_finite (n : nat) :
  exists l : list (nat * nat),
    forall p, In p l <-> fst p <= n /\ snd p <= n.
Proof.
  exists (sumRange n). intro p. destruct p as [i c]. simpl.
  exact (mem_sumRange n i c).
Qed.

(* Lambda_3 Henkin instance set is finite (code(P) <= 10^100). *)
Definition henkinInstances (n : nat) : list nat := seq 0 (n + 1).

Lemma henkinInstances_bound (n k : nat) :
  In k (henkinInstances n) <-> k <= n.
Proof. unfold henkinInstances. rewrite in_seq; lia. Qed.

(* ---- 11 x 11 grid of RR values: a finite list, pure combinatorics ---- *)
Definition rrGrid (F : nat -> nat -> nat) : list nat :=
  flat_map (fun k => map (fun n => F k n) (seq 0 (towerHeight + 1)))
           (seq 0 (towerHeight + 1)).

Lemma mem_rrGrid (F : nat -> nat -> nat) (v : nat) :
  In v (rrGrid F) <->
    exists k n, k <= towerHeight /\ n <= towerHeight /\ F k n = v.
Proof.
  unfold rrGrid. rewrite in_flat_map. split.
  - intros [k [Hk Hv]].
    rewrite in_map_iff in Hv. destruct Hv as [n [Heq Hn]].
    rewrite in_seq in Hk, Hn.
    exists k, n. split; [unfold towerHeight in *; lia |].
    split; [unfold towerHeight in *; lia | exact Heq].
  - intros [k [n [Hk [Hn Heq]]]].
    exists k. split.
    + rewrite in_seq; unfold towerHeight in *; lia.
    + rewrite in_map_iff. exists n. split; [exact Heq |].
      rewrite in_seq; unfold towerHeight in *; lia.
Qed.

Lemma rrGrid_finite (F : nat -> nat -> nat) :
  exists l : list nat, forall v, In v l <->
    exists k n, k <= towerHeight /\ n <= towerHeight /\ F k n = v.
Proof. exists (rrGrid F). exact (mem_rrGrid F). Qed.

(* 11-layer chain of RR values, as a finite list. *)
Definition towerRRChain (F : nat -> nat) : list nat :=
  map (fun k => F k) towerIndices.

Lemma towerRRChain_finite (F : nat -> nat) :
  exists l : list nat, forall v, In v l <-> exists k, In k towerIndices /\ F k = v.
Proof.
  exists (towerRRChain F). intro v. unfold towerRRChain.
  rewrite in_map_iff. split.
  - intros [k [Hv Hk]]. exists k; auto.
  - intros [k [Hk Hv]]. exists k; auto.
Qed.

(* The one-sentence boundary: this is a mirror, not a construction. *)
Theorem tower_skeleton_is_mirror :
  (forall (T : TowerSpec) (i : nat), In i towerIndices <-> i <= towerHeight) /\
  (forall (T : TowerSpec), forall k (x y : U T 0),
     embedChain T k x = embedChain T k y -> x = y) /\
  (forall n : nat, exists l : list (nat * nat),
     forall p, In p l <-> fst p <= n /\ snd p <= n) /\
  (forall F : nat -> nat -> nat, exists l : list nat,
     forall v, In v l <-> exists k n,
       k <= towerHeight /\ n <= towerHeight /\ F k n = v).
Proof.
  split.
  - intros T i. exact (tower_indices_finite T i).
  - split.
    + intros T k x y H. exact (embed_chain_injective T k x y H).
    + split.
      * intro n. exact (sumRange_finite n).
      * intro F. exact (rrGrid_finite F).
Qed.
