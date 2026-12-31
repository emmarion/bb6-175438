From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Local Open Scope N_scope.
Lemma LpN_le_S p : LpN p <= LpN (S p).
Proof. rewrite LpN_S. lia. Qed.
Lemma LpN_mono j : forall p, LpN p <= LpN (j + p).
Proof.
  induction j as [|j IH]; intro p; [cbn; lia|].
  replace (S j + p)%nat with (S (j + p)) by lia. specialize (IH p). pose proof (LpN_le_S (j + p)). lia.
Qed.
Lemma blk_top1 p k : k + 1 <= LpN p -> blkN (S p) (LpN (S p) - k) = lin3k_phi.pA :: blkN p (LpN p - (k + 1)).
Proof.
  intro H. cbn [blkN]. rewrite LpN_S.
  repeat match goal with
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
  end.
  f_equal. f_equal. lia.
Qed.
Theorem blk_top j : forall p k, k + N.of_nat j <= LpN p ->
  blkN (j + p) (LpN (j + p) - k) = repeat lin3k_phi.pA j ++ blkN p (LpN p - (k + N.of_nat j)).
Proof.
  induction j as [|j IH]; intros p k H.
  - cbn [repeat app Nat.add]. f_equal. lia.
  - replace (S j + p)%nat with (S (j + p)) by lia.
    pose proof (LpN_mono j p).
    rewrite blk_top1 by lia. rewrite (IH p (k + 1)) by lia.
    cbn [repeat app]. f_equal. f_equal. f_equal. lia.
Qed.
Local Close Scope N_scope.
Lemma cellsW_repA m w : cellsW (repeat lin3k_phi.pA m ++ w) = (N.of_nat m + cellsW w)%N.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repeat app cellsW ccl]. rewrite IH. lia. Qed.
