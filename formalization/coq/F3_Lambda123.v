(* F3_Lambda123.v -- Stage F3 (Lambda_1 < Lambda_2 < Lambda_3
   ALPHABETS, syntactic side) for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 and serves STATUS.md #9.

   Parallel to lean/F3_Lambda123.lean on the Coq route:
     - Sym2 / Sym3 inductive alphabets (Lambda_2 adds finite prefixes
       c_i, F_i, R_i; Lambda_3 adds the Henkin family Theta(n));
     - explicit Goedel codes code2 / code3 with DISJOINT congruence
       classes, so injectivity is lia, not an assumption;
     - symbol weights, exact |phi| <= n candidate sets, and a generic
       completeness lemma mem_wordsA for words over any finite alphabet;
     - the Lambda_1 -> Lambda_3 injection liftTo3 is proved injective and
       ZERO-COST in size.

   HONESTY BOUNDARY: this is the SYNTACTIC side only. The strictness
   "Lambda_1 < Lambda_2 < Lambda_3" is NOT proved here: it needs the
   diagonalisation-gain / interpretation interfaces (G1', G2), which on
   this route are not yet constructed. No semantics for c_i/F_i/R_i/
   Theta(n), no set theory, no GU / large cardinal axiom, NO Admitted.
   STATUS.md's 15 assertion grades are unchanged; #9 stays A.

   Dependencies are loaded once by All.v (single topological Load chain).
   NO Admitted. *)

(* Dependencies: F1_Syntax.v, F1_Enum.v, F1_EnumExact.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia.
Import ListNotations.

(* (1) Lambda_2 alphabet: Lambda_1 plus finite prefixes of the
   constant / function / relation families. Indices stay Nat, so
   finiteness is enforced by the size budget, not by an assertion. *)
Inductive Sym2 : Set :=
| S2base (s : Sym)
| S2const (i : nat)
| S2fun1 (i : nat)
| S2rel1 (i : nat).

(* Lambda_3 alphabet: Lambda_2 plus unary Henkin function Theta, with
   finitely many instances selected by a Nat code. *)
Inductive Sym3 : Set :=
| S3sig2 (s : Sym2)
| S3theta (n : nat).

Definition formula2 := list Sym2.
Definition formula3 := list Sym3.

Definition sym2OfSym (s : Sym) : Sym2 := S2base s.
Definition sym3OfSym2 (s : Sym2) : Sym3 := S3sig2 s.
Definition sym3OfSym (s : Sym) : Sym3 := S3sig2 (S2base s).

Lemma sym2OfSym_inj : forall a b : Sym, sym2OfSym a = sym2OfSym b -> a = b.
Proof. intros a b H; injection H as H2; exact H2. Qed.

Lemma sym3OfSym2_inj : forall a b : Sym2, sym3OfSym2 a = sym3OfSym2 b -> a = b.
Proof. intros a b H; injection H as H2; exact H2. Qed.

Lemma sym3OfSym_inj : forall a b : Sym, sym3OfSym a = sym3OfSym b -> a = b.
Proof.
  intros a b H. unfold sym3OfSym in H.
  injection H as H1. exact H1.
Qed.

(* (2) Explicit Goedel codes, disjoint congruence classes. *)
Definition code2 (s : Sym2) : nat :=
  match s with
  | S2base t => 4 * code t
  | S2const i => 4 * i + 1
  | S2fun1 i => 4 * i + 2
  | S2rel1 i => 4 * i + 3
  end.

Definition code3 (s : Sym3) : nat :=
  match s with
  | S3sig2 t => 2 * code2 t
  | S3theta n => 2 * n + 1
  end.

Lemma code2_inj : forall s t : Sym2, code2 s = code2 t -> s = t.
Proof.
  intros s t H. destruct s; destruct t; simpl in H;
  try solve [ exfalso; lia ].
  all: try solve [ f_equal; lia ].
  (* remaining case: S2base vs S2base *)
  f_equal; apply code_inj; lia.
Qed.

Lemma code3_inj : forall s t : Sym3, code3 s = code3 t -> s = t.
Proof.
  intros s t H. destruct s; destruct t; simpl in H;
  try solve [ exfalso; lia ].
  all: try solve [ f_equal; lia ].
  (* remaining case: S3sig2 vs S3sig2 *)
  f_equal; apply code2_inj; lia.
Qed.

(* (3) Symbol weights, same convention as F1: index-carrying symbols
   cost i+1, so a weight bound bounds the available indices. *)
Definition sym_size2 (s : Sym2) : nat :=
  match s with
  | S2base t => sym_size t
  | S2const i => i + 1
  | S2fun1 i => i + 1
  | S2rel1 i => i + 1
  end.

Definition sym_size3 (s : Sym3) : nat :=
  match s with
  | S3sig2 t => sym_size2 t
  | S3theta n => n + 1
  end.

Fixpoint size2 (phi : formula2) : nat :=
  match phi with [] => 0 | s :: t => sym_size2 s + size2 t end.

Fixpoint size3 (phi : formula3) : nat :=
  match phi with [] => 0 | s :: t => sym_size3 s + size3 t end.

Lemma sym_size2_pos : forall s : Sym2, 1 <= sym_size2 s.
Proof.
  intros s; destruct s as [t | i | i | i]; simpl; try lia.
  pose proof (sym_size_pos t); lia.
Qed.

Lemma sym_size3_pos : forall s : Sym3, 1 <= sym_size3 s.
Proof. destruct s; simpl; [ apply sym_size2_pos | lia ]. Qed.

Lemma length_le_size3 : forall phi : formula3, length phi <= size3 phi.
Proof.
  induction phi as [|s t IH]; simpl.
  - lia.
  - pose proof (sym_size3_pos s); lia.
Qed.

Lemma size3_sym3OfSym : forall s : Sym,
  sym_size3 (sym3OfSym s) = sym_size s.
Proof. intro s; destruct s; simpl; lia. Qed.

(* (4) Finite alphabet enumerations. *)
Definition var_sym2 (n : nat) : list Sym2 :=
  flat_map (fun i => [S2const i; S2fun1 i; S2rel1 i]) (seq 0 n).

Lemma in_var_sym2 : forall (n i : nat) (s : Sym2),
  (s = S2const i \/ s = S2fun1 i \/ s = S2rel1 i) -> i < n ->
  In s (var_sym2 n).
Proof.
  intros n i s Hs Hi. unfold var_sym2.
  apply in_flat_map. exists i. split.
  - rewrite in_seq; lia.
  - destruct Hs as [H | [H | H]]; subst; simpl; auto.
Qed.

Definition syms2_upto (n : nat) : list Sym2 :=
  match n with
  | 0 => []
  | S k => map S2base (syms_upto (S k)) ++ var_sym2 (S k)
  end.

Lemma syms2_upto_spec : forall (n : nat) (s : Sym2),
  sym_size2 s <= n -> In s (syms2_upto n).
Proof.
  intros n s H. destruct n as [|k].
  - pose proof (sym_size2_pos s); lia.
  - destruct s as [t | i | i | i]; simpl in H; unfold syms2_upto; rewrite in_app_iff.
    + left. apply in_map_iff. exists t. split; [reflexivity |].
      apply syms_upto_spec. exact H.
    + right. apply in_var_sym2 with (i := i); [left; reflexivity | lia].
    + right. apply in_var_sym2 with (i := i); [right; left; reflexivity | lia].
    + right. apply in_var_sym2 with (i := i); [right; right; reflexivity | lia].
Qed.

Definition var_sym3 (n : nat) : list Sym3 :=
  map (fun i => S3theta i) (seq 0 n).

Lemma in_var_sym3 : forall (n i : nat),
  i < n -> In (S3theta i) (var_sym3 n).
Proof.
  intros n i Hi. unfold var_sym3. apply in_map_iff. exists i. split;
  [reflexivity | rewrite in_seq; lia].
Qed.

Definition syms3_upto (n : nat) : list Sym3 :=
  match n with
  | 0 => []
  | S k => map S3sig2 (syms2_upto (S k)) ++ var_sym3 (S k)
  end.

Lemma syms3_upto_spec : forall (n : nat) (s : Sym3),
  sym_size3 s <= n -> In s (syms3_upto n).
Proof.
  intros n s H. destruct n as [|k].
  - pose proof (sym_size3_pos s); lia.
  - destruct s as [t | i]; simpl in H; unfold syms3_upto; rewrite in_app_iff.
    + left. apply in_map_iff. exists t. split; [reflexivity |].
      apply syms2_upto_spec. exact H.
    + right. apply in_var_sym3. lia.
Qed.

(* (5) Generic word enumeration over ANY finite alphabet. *)
Fixpoint wordsA {A : Type} (a : list A) (k : nat) : list (list A) :=
  match k with
  | 0 => [[]]
  | S k' => flat_map (fun s => map (fun w => s :: w) (wordsA a k')) a
  end.

Lemma mem_wordsA : forall {A : Type} (a : list A) (k : nat) (phi : list A),
  In phi (wordsA a k) <-> length phi = k /\ (forall s, In s phi -> In s a).
Proof.
  intros A a k. induction k as [|k IH]; intros phi; split.
  - intro H. simpl in H. destruct H as [Heq | Hbad].
    + subst phi. simpl. split; [reflexivity | intros s Hs; contradiction].
    + contradiction.
  - intros [Hlen _]. destruct phi as [|s t].
    + simpl. left; reflexivity.
    + simpl in Hlen; lia.
  - intro H. simpl in H.
    apply in_flat_map in H. destruct H as [s [Hs Hw]].
    apply in_map_iff in Hw. destruct Hw as [w [Hweq Hwk]].
    apply IH in Hwk. destruct Hwk as [Hlen Hall].
    subst phi. split.
    + simpl; lia.
    + intros x Hx. simpl in Hx. destruct Hx as [Hxs | Hxt].
      * subst x; exact Hs.
      * exact (Hall x Hxt).
  - intros [Hlen Hall]. destruct phi as [|s t].
    + simpl in Hlen; lia.
    + simpl in Hlen.
      assert (Hs : In s a) by (apply Hall; simpl; left; reflexivity).
      assert (Ht : forall x, In x t -> In x a) by
        (intros x Hx; apply Hall; simpl; right; exact Hx).
      assert (Hlent : length t = k) by lia.
      assert (Hwk : In t (wordsA a k)) by
        (apply (proj2 (IH t)); split; [exact Hlent | exact Ht]).
      simpl. apply in_flat_map. exists s. split; [exact Hs |].
      apply in_map_iff. exists t. split; [reflexivity | exact Hwk].
Qed.

Definition formulas3_upto (n : nat) : list formula3 :=
  flat_map (wordsA (syms3_upto n)) (seq 0 (n + 1)).

Lemma sym_size3_le_size3_of_mem : forall (phi : formula3) (s : Sym3),
  In s phi -> sym_size3 s <= size3 phi.
Proof.
  induction phi as [|a t IH]; intros s Hs; simpl in Hs.
  - contradiction.
  - destruct Hs as [Heq | Hrest].
    + subst s; simpl; lia.
    + specialize (IH s Hrest); simpl; lia.
Qed.

Lemma size3_mem_formulas3_upto : forall (n : nat) (phi : formula3),
  size3 phi <= n -> In phi (formulas3_upto n).
Proof.
  intros n phi Hsize. unfold formulas3_upto.
  apply in_flat_map. exists (length phi). split.
  - rewrite in_seq. pose proof (length_le_size3 phi). lia.
  - apply (proj2 (mem_wordsA (syms3_upto n) (length phi) phi)).
    split; [reflexivity |].
    intros s Hs. apply syms3_upto_spec.
    pose proof (sym_size3_le_size3_of_mem phi s Hs); lia.
Qed.

(* Exact |phi| <= n candidate set (the superset above is NOT exact). *)
Definition formulas3_exact (n : nat) : list formula3 :=
  filter (fun phi => Nat.leb (size3 phi) n) (formulas3_upto n).

Lemma mem_formulas3_exact : forall (n : nat) (phi : formula3),
  In phi (formulas3_exact n) <-> size3 phi <= n.
Proof.
  intros n phi. unfold formulas3_exact. rewrite filter_In. split.
  - intros [_ Htrue]. apply Nat.leb_le. exact Htrue.
  - intro H. split.
    + apply size3_mem_formulas3_upto. exact H.
    + apply Nat.leb_le. exact H.
Qed.

Lemma formulas3_exact_subset : forall (n : nat) (phi : formula3),
  In phi (formulas3_exact n) -> In phi (formulas3_upto n).
Proof.
  intros n phi H. unfold formulas3_exact in H. rewrite filter_In in H. exact (proj1 H).
Qed.

(* (6) Lambda_1 -> Lambda_3 injection: injective and ZERO size overhead. *)
Definition liftTo3 (phi : formula) : formula3 := map sym3OfSym phi.

Lemma liftTo3_inj : forall p q : formula, liftTo3 p = liftTo3 q -> p = q.
Proof.
  induction p as [|a t IH]; intros q H; destruct q as [|b u].
  - reflexivity.
  - simpl in H; inversion H.
  - simpl in H; inversion H.
  - simpl in H. injection H as Hab Htu.
    subst b.
    f_equal. apply IH. exact Htu.
Qed.

Lemma liftTo3_size : forall phi : formula, size3 (liftTo3 phi) = size phi.
Proof.
  induction phi as [|s t IH].
  - reflexivity.
  - unfold liftTo3. simpl. fold (liftTo3 t).
    destruct s; simpl; rewrite IH; reflexivity.
Qed.

(* (7) Parsing uniqueness is automatic: decodeForm is a function. *)
Lemma decodeForm_is_function : forall (phi : formula) (p q : Form),
  decodeForm phi = Some p -> decodeForm phi = Some q -> p = q.
Proof.
  intros phi p q Hp Hq. rewrite Hp in Hq. injection Hq as Heq. exact Heq.
Qed.

(* The gate that is NOT passed: the strictness interfaces. *)
Lemma lambda_chain_syntactic_only :
  (forall (n : nat) (phi : formula3), size3 phi <= n ->
     In phi (formulas3_exact n)) /\
  (forall p q : formula, liftTo3 p = liftTo3 q -> p = q).
Proof.
  split.
  - intros n phi H; apply (proj2 (mem_formulas3_exact n phi)); exact H.
  - exact liftTo3_inj.
Qed.
