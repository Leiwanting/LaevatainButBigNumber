(* F2_Oracle.v -- Stage F2 (string <-> AST bridge, satStr, O_f clause)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 1 (Sat), section 2 (oracle
   micro-language, "(f,n)-nameable", unique-naming condition); serves
   STATUS.md assertion #1.

   HONESTY BOUNDARY: the O_f clause is expressed via natEmb in the
   parameterised Model of F2_Sat.v; no ZFC universe, no Grothendieck
   universe axiom, no custom axioms. satStr recovers the AST by decodeForm
   (a function, hence parsing is unique).

   Dependencies are loaded once by All.v (single topological Load chain).
   NO Admitted. *)

(* Dependencies: F1_Syntax.v -> F2_Sat.v (loaded once by All.v). *)

Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
               Coq.micromega.Lia.
Import ListNotations.

(* Fully-parenthesised prefix encoding into the F1 symbol-string alphabet.
   Mirrors F2_Sat.lean's encode. *)
Fixpoint encode (p : Form) : formula :=
  match p with
  | Fmem i j => [Slp; Smem; Svar i; Svar j; Srp]
  | Feq i j => [Slp; Seq; Svar i; Svar j; Srp]
  | Foracle i j => [Slp; Soracle; Svar i; Svar j; Srp]
  | Fnot p => [Slp; Snot] ++ encode p ++ [Srp]
  | Fand p q => [Slp; Sand] ++ encode p ++ encode q ++ [Srp]
  | Fex i p => [Slp; Sex; Svar i] ++ encode p ++ [Srp]
  end.

(* Structural recursion on a Nat fuel; Coq generates ordinary equational
   lemmas, no well-founded recursion complications. *)
Fixpoint decodeFuel (k : nat) (phi : formula) : option (Form * formula) :=
  match k with
  | 0 => None
  | S k' =>
    match phi with
    | Slp :: Smem :: Svar i :: Svar j :: Srp :: t => Some (Fmem i j, t)
    | Slp :: Seq :: Svar i :: Svar j :: Srp :: t => Some (Feq i j, t)
    | Slp :: Soracle :: Svar i :: Svar j :: Srp :: t => Some (Foracle i j, t)
    | Slp :: Snot :: t =>
        match decodeFuel k' t with
        | Some (p, Srp :: t') => Some (Fnot p, t')
        | _ => None
        end
    | Slp :: Sand :: t =>
        match decodeFuel k' t with
        | Some (p, u) =>
            match decodeFuel k' u with
            | Some (q, Srp :: t') => Some (Fand p q, t')
            | _ => None
            end
        | _ => None
        end
    | Slp :: Sex :: Svar i :: t =>
        match decodeFuel k' t with
        | Some (p, Srp :: t') => Some (Fex i p, t')
        | _ => None
        end
    | _ => None
    end
  end.

Definition decode (phi : formula) : option (Form * formula) :=
  decodeFuel (length phi + 1) phi.

(* Key lemma: decodeFuel reconstructs p from (encode p ++ t), given enough
   fuel. Proven by induction on p with the fuel handled by lia. *)
Lemma decodeFuel_encode_append (p : Form) (t : formula) (k : nat)
  (hk : length (encode p) + 1 <= k) :
  decodeFuel k (encode p ++ t) = Some (p, t).
Proof.
  generalize dependent t.
  generalize dependent k.
  induction p as [i j | i j | p IH | p IHp q IHq | i p IH | i j];
    intros k hk t.
  - destruct k as [|k']; simpl in hk; [lia | simpl; reflexivity].
  - destruct k as [|k']; simpl in hk; [lia | simpl; reflexivity].
  - destruct k as [|k'].
    + simpl in hk; lia.
    + simpl.
      assert (hk' : length (encode p) + 1 <= k') by
        (simpl in hk; rewrite app_length in hk; simpl in hk; lia).
      pose proof (IH k' hk' ([Srp] ++ t)) as Hr.
      rewrite <- app_assoc.
      rewrite Hr. reflexivity.
  - destruct k as [|k'].
    + simpl in hk; lia.
    + simpl.
      assert (hk_p : length (encode p) + 1 <= k') by
        (simpl in hk; repeat rewrite app_length in hk; simpl in hk; lia).
      assert (hk_q : length (encode q) + 1 <= k') by
        (simpl in hk; repeat rewrite app_length in hk; simpl in hk; lia).
      pose proof (IHp k' hk_p (encode q ++ [Srp] ++ t)) as H1.
      pose proof (IHq k' hk_q ([Srp] ++ t)) as H2.
      repeat rewrite <- app_assoc.
      rewrite H1. rewrite H2. reflexivity.
  - destruct k as [|k'].
    + simpl in hk; lia.
    + simpl.
      assert (hk' : length (encode p) + 1 <= k') by
        (simpl in hk; rewrite app_length in hk; simpl in hk; lia).
      pose proof (IH k' hk' ([Srp] ++ t)) as Hr.
      rewrite <- app_assoc.
      rewrite Hr. reflexivity.
  - destruct k as [|k']; simpl in hk; [lia | simpl; reflexivity].
Qed.

Lemma decode_encode_append (p : Form) (t : formula) :
  decode (encode p ++ t) = Some (p, t).
Proof.
  unfold decode.
  apply decodeFuel_encode_append.
  rewrite app_length. lia.
Qed.

Lemma decode_encode (p : Form) : decode (encode p) = Some (p, []).
Proof.
  pose proof (decode_encode_append p []) as H.
  rewrite <- app_nil_end in H.
  exact H.
Qed.

Lemma encode_inj (p q : Form) (h : encode p = encode q) : p = q.
Proof.
  pose proof (decode_encode p) as Hp.
  pose proof (decode_encode q) as Hq.
  unfold decode in Hp, Hq.
  rewrite h in Hp.
  rewrite Hp in Hq.
  injection Hq as Hpq.
  exact Hpq.
Qed.

(* decodeForm: the parsed formula, requiring the tail to be empty. *)
Definition decodeForm (phi : formula) : option Form :=
  match decode phi with
  | Some (p, []) => Some p
  | _ => None
  end.

Lemma decodeForm_encode (p : Form) : decodeForm (encode p) = Some p.
Proof.
  unfold decodeForm. rewrite decode_encode. reflexivity.
Qed.

(* Symbol-string semantics: illegal encodings name nothing. *)
Definition satStr (M : Model) (f : nat -> nat) (phi : formula) (m : nat) : Prop :=
  match decodeForm phi with
  | Some p => satAt M f p m
  | None => False
  end.

Lemma satStr_encode (M : Model) (f : nat -> nat) (p : Form) (m : nat) :
  satStr M f (encode p) m <-> satAt M f p m.
Proof.
  unfold satStr. rewrite decodeForm_encode. tauto.
Qed.

(* The unique-naming predicate of F2_Nam.v, at string level, agrees with
   UniqueNamesAt on encoded formulas. *)
Definition UniqueNamesStr (M : Model) (f : nat -> nat)
  (phi : formula) (m : nat) : Prop :=
  satStr M f phi m /\ forall m', satStr M f phi m' -> m' = m.

Lemma uniqueNamesStr_encode (M : Model) (f : nat -> nat) (p : Form) (m : nat) :
  UniqueNamesStr M f (encode p) m <-> UniqueNamesAt M f p m.
Proof.
  unfold UniqueNamesStr, UniqueNamesAt.
  split.
  - intros [h1 h2]. split.
    + apply (proj1 (satStr_encode M f p m)). exact h1.
    + intros m' hm'.
      apply h2. apply (proj2 (satStr_encode M f p m')). exact hm'.
  - intros [h1 h2]. split.
    + apply (proj2 (satStr_encode M f p m)). exact h1.
    + intros m' hm'.
      apply h2. apply (proj1 (satStr_encode M f p m')). exact hm'.
Qed.

(* formSize: the |phi| used by the exact candidate set, at AST level. *)
Definition formSize (p : Form) : nat := size (encode p).

(* The oracle clause in string form: O_f(a,b) <=> f(a)=b, via natEmb. *)
Lemma oracle_satStr (M : Model) (f : nat -> nat) (i j : nat) (m : nat) :
  satStr M f (encode (Foracle i j)) m <->
    exists a b, assignOf M m i = natEmb M a /\
                assignOf M m j = natEmb M b /\ f a = b.
Proof.
  rewrite satStr_encode.
  unfold satAt, sat, assignOf.
  tauto.
Qed.
