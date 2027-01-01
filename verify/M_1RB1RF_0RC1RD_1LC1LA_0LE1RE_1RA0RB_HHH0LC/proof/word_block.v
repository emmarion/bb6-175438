(* The words of a register letter by letter: their index, value, number of cells, and the word that belongs to an index. *)
From BusyCoq Require Import Individual62.
From L3 Require register_round register_jump register_size.
Import register_round register_jump.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition nfz (x : ps) : bool := match x with pDp | pBp => false | _ => true end.
Definition ccl (x : ps) : N := match x with pA => 1 | pB => 2 | pBp => 3 | pC => 0 | pD => 1 | pDp => 2 end.
Fixpoint cellsW (w : list ps) : N := match w with [] => 0 | x :: v => ccl x + cellsW v end.
(* The cells of the word that stands c below the last index of size n. *)
Definition kapG (c : N) (n : nat) : N := cellsW (blkN n (LpN n - c)).
Lemma LpN_pos m : 1 <= LpN m.
Proof. induction m; cbn [LpN]; lia. Qed.
Lemma LpN_S m : LpN (S m) = 4 * LpN m + 1.
Proof. reflexivity. Qed.
Ltac ncases := repeat match goal with
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
  end.

Local Open Scope Z_scope.
(* THE INDEX of a word of any letters: the place of its first letter and the index of the rest. *)
Fixpoint ix (w : list ps) : Z := match w with [] => 0 | x :: v => Z.of_nat (letterAt (Lp (length v)) x) - Z.of_nat (Lp (length v)) + ix v end.
(* A word of the register: behind a mark the rest has its last index, and behind pA it has not. *)
Fixpoint okG (w : list ps) : Prop :=
  match w with
  | [] => True
  | x :: v => okG v /\ match x with pDp | pBp => ix v + 1 = Z.of_nat (Lp (length v)) | pA => ix v + 2 <= Z.of_nat (Lp (length v)) | _ => True end
  end.
(* Such a word is the word of its index, which lies below L, and every index has one. *)
Theorem ix_ok w : okG w -> 0 <= ix w < Z.of_nat (Lp (length w)) /\ blk (length w) (Z.to_nat (ix w)) = w.
Proof.
  induction w as [|x v IH]; [intros _; split; [cbn; lia|reflexivity]|]. intros [K H]. destruct (IH K) as [B E]. cbn [ix length].
  assert (F : restOK (Lp (length v)) x (Z.to_nat (ix v))) by (split; [lia|destruct x; lia]).
  rewrite (blk_front _ x _ _ F) by (destruct x; cbn [letterAt]; lia). rewrite E. split; [|reflexivity]. cbn [Lp]. destruct x; cbn [letterAt]; lia.
Qed.
Theorem word_ix P : forall rho, (rho < Lp P)%nat -> okG (blk P rho) /\ ix (blk P rho) = Z.of_nat rho.
Proof.
  induction P as [|P IH]; intros rho H; [cbn in *; split; [exact I|lia]|]. destruct (front_ex P rho H) as (x & r & F & E). rewrite (blk_front P x r rho F E).
  destruct F as [L F]. destruct (IH r L) as [K V]. cbn [okG ix]. rewrite blk_len, V. split; [split; [exact K|destruct x; lia]|lia].
Qed.
Local Close Scope Z_scope.
Lemma cellsW_app u v : cellsW (u ++ v) = cellsW u + cellsW v.
Proof. induction u as [|x u IH]; cbn [app cellsW]; lia. Qed.
Definition pairOf (t : N) : ps := if t =? 0 then pD else if t =? 1 then pC else if t =? 2 then pB else pA.
Fixpoint nfrz (w : list ps) : N := match w with [] => 0 | x :: v => (if nfz x then 0 else 1) + nfrz v end.
Lemma nfrz_app u v : nfrz (u ++ v) = nfrz u + nfrz v.
Proof. induction u as [|x u IH]; [reflexivity|]. cbn [app nfrz]. rewrite IH. lia. Qed.
(* A fresh register of size P: the head digit 0 and the word wFresh P. A blocked fall ends in one, and a dropped marker leaves one. *)
Definition wFresh (P : nat) : list ps := blkN P (LpN P - 3).
