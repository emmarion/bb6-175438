(* The first letters of a block word near the top index are all A. *)
From BusyCoq Require Import Individual62.
From L3 Require Import register_round register_jump word_block.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Local Open Scope N_scope.
Lemma LpN_mono a b : (a <= b)%nat -> LpN a <= LpN b.
Proof. induction 1 as [|b H IH]; [lia|]. rewrite LpN_S. lia. Qed.
Lemma blk_top1 p k : k + 1 <= LpN p -> blkN (S p) (LpN (S p) - k) = register_round.pA :: blkN p (LpN p - (k + 1)).
Proof.
  intro H. cbn [blkN]. rewrite LpN_S.
  repeat match goal with
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
  end.
  f_equal. f_equal. lia.
Qed.
Theorem blk_top j : forall p k, k + N.of_nat j <= LpN p ->
  blkN (j + p) (LpN (j + p) - k) = repeat register_round.pA j ++ blkN p (LpN p - (k + N.of_nat j)).
Proof.
  induction j as [|j IH]; intros p k H.
  - cbn [repeat app Nat.add]. f_equal. lia.
  - replace (S j + p)%nat with (S (j + p)) by lia.
    pose proof (LpN_mono p (j + p) ltac:(lia)).
    rewrite blk_top1 by lia. rewrite (IH p (k + 1)) by lia.
    cbn [repeat app]. f_equal. f_equal. f_equal. lia.
Qed.
(* The word that is c before the last index, in the form that computes: all but its last 8 letters are pA, as long as c is small. *)
Definition topWord (c : N) (p : nat) : list register_round.ps :=
  let q := Nat.min 8 p in let k := c + N.of_nat (p - q) in
  if k <=? LpN q then repeat register_round.pA (p - q) ++ blkN q (LpN q - k) else blkN p (LpN p - c).
Lemma topWord_eq c p : topWord c p = blkN p (LpN p - c).
Proof.
  unfold topWord. cbv zeta. destruct (N.leb_spec (c + N.of_nat (p - Nat.min 8 p)) (LpN (Nat.min 8 p))); [|reflexivity].
  rewrite <- blk_top by assumption. replace (p - Nat.min 8 p + Nat.min 8 p)%nat with p by lia. reflexivity.
Qed.
Local Close Scope N_scope.
(* The cells of such a word, as a number that is quick to compute. *)
Definition kapZ (c : N) (p : nat) : Z := Z.of_N (cellsW (topWord c p)).
Lemma kapZ_eq c p : kapZ c p = Z.of_N (kapG c p).
Proof. unfold kapZ. rewrite topWord_eq. reflexivity. Qed.
Lemma cellsW_repA m w : cellsW (repeat register_round.pA m ++ w) = (N.of_nat m + cellsW w)%N.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repeat app cellsW ccl]. rewrite IH. lia. Qed.
