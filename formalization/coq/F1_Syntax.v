(* F1_Syntax.v -- Stage F1 (encoding layer) for Laevatain's Number
   Corresponds to DEFINITION.md section 1 (meta-theoretic convention)
   and section 2 (oracle micro-language); serves STATUS.md assertion #1
   at the encoding layer only.
   NO Sat, NO oracle semantics, NO set theory, NO axioms, NO large cardinals.
   Exit criterion of F1: decidable computation of length(phi) <= n.
   Completeness of formulas_upto is deferred to F1_Enum.v. *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat Coq.micromega.Lia.
Import ListNotations.

(* Finite alphabet with indexed variables. Svar i is ONE symbol. *)
Inductive Sym : Set :=
| Smem | Seq | Snot | Sand | Sex | Slp | Srp | Scomma | Soracle
| Svar (i : nat).

(* Explicit Goedel correspondence at the symbol level; injective. *)
Definition code (s : Sym) : nat :=
  match s with
  | Smem => 0 | Seq => 1 | Snot => 2 | Sand => 3 | Sex => 4
  | Slp => 5 | Srp => 6 | Scomma => 7 | Soracle => 8
  | Svar i => 9 + 2 * i
  end.

Lemma code_inj : forall s t, code s = code t -> s = t.
Proof.
  intros s t. destruct s; destruct t; simpl; intro H;
  first [ solve [ f_equal; lia ] | solve [ lia ] | reflexivity ].
Qed.

(* Symbol weight: x_i costs i+1, so a length bound bounds the index set.
   This makes "finitely many formulas of length <= n" true. *)
Definition sym_size (s : Sym) : nat :=
  match s with Svar i => i + 1 | _ => 1 end.

Definition formula := list Sym.

Fixpoint size (phi : formula) : nat :=
  match phi with
  | [] => 0
  | s :: t => sym_size s + size t
  end.

Lemma size_var_bound : forall i n, size [Svar i] <= n -> i < n.
Proof. intros; simpl in H; lia. Qed.

(* Decidable length check. *)
Definition length_ok (n : nat) (phi : formula) : bool :=
  Nat.leb (size phi) n.

Lemma length_ok_spec : forall n phi,
  length_ok n phi = true <-> size phi <= n.
Proof. intros; unfold length_ok; apply Nat.leb_le. Qed.

Example ex_length_ok : length_ok 3 [Smem; Svar 2] = false.
Proof. reflexivity. Qed.

(* Finite symbol enumeration for the F2 finiteness lemma. *)
Fixpoint var_syms (n : nat) : list Sym :=
  match n with
  | 0 => []
  | S k => var_syms k ++ [Svar k]
  end.

Lemma in_var_syms : forall n i, In (Svar i) (var_syms n) <-> i < n.
Proof.
  induction n as [|k IH]; intros i.
  - cbn [var_syms]. split; [ intro H; inversion H | intro H; lia ].
  - cbn [var_syms]. rewrite in_app_iff, IH. split.
    + intros [Hlt | Hrest]. lia.
      apply in_inv in Hrest. destruct Hrest as [Heq | Hnil].
      * inversion Heq; subst; lia.
      * inversion Hnil.
    + intro Hi. destruct (Nat.eq_dec i k) as [e | ne].
      * right; simpl; left; subst; reflexivity.
      * left; lia.
Qed.

Definition fixed_syms : list Sym :=
  [Smem; Seq; Snot; Sand; Sex; Slp; Srp; Scomma; Soracle].

Definition syms_upto (n : nat) : list Sym :=
  match n with
  | 0 => []
  | S k => fixed_syms ++ var_syms (S k)
  end.

Lemma syms_upto_spec : forall n s, sym_size s <= n -> In s (syms_upto n).
Proof.
  intros n s H. destruct n as [|k].
  - destruct s; simpl in H; exfalso; lia.
  - destruct s; simpl in H; unfold syms_upto; rewrite in_app_iff.
    all: try solve [left; unfold fixed_syms; simpl; auto 20].
    right; apply in_var_syms; lia.
Qed.

(* Enumerate all words over a finite alphabet, then all size-bounded formulas.
   Completeness proof (words_spec / formulas_upto_spec) is F1_Enum.v. *)
Fixpoint words (a : list Sym) (len : nat) : list formula :=
  match len with
  | 0 => [[]]
  | S k => flat_map (fun s => map (fun w => s :: w) (words a k)) a
  end.

Definition formulas_upto (n : nat) : list formula :=
  flat_map (words (syms_upto n)) (seq 0 (n + 1)).
