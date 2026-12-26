From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma blk_top P c : (1 <= c)%N -> (c + 1 <= LpN P)%N ->
  blkN (S P) (LpN (S P) - c) = lin3k_phi.pA :: blkN P (LpN P - (c + 1)).
Proof.
  intros H1 H2. rewrite LpN_S. cbn [blkN].
  destruct (N.eqb_spec (4 * LpN P + 1 - c) 0); [lia|]. destruct (N.leb_spec (4 * LpN P + 1 - c) (LpN P)); [lia|].
  destruct (N.leb_spec (4 * LpN P + 1 - c) (2 * LpN P)); [lia|].
  destruct (N.eqb_spec (4 * LpN P + 1 - c) (2 * LpN P + 1)); [lia|].
  destruct (N.leb_spec (4 * LpN P + 1 - c) (3 * LpN P + 1)); [lia|].
  f_equal. f_equal. lia.
Qed.
Lemma blk_tops t : forall m c, (1 <= c)%N -> (c + N.of_nat m <= LpN t)%N ->
  blkN (m + t) (LpN (m + t) - c) = repeat lin3k_phi.pA m ++ blkN t (LpN t - (c + N.of_nat m)).
Proof.
  induction m as [|m IH]; intros c H1 H2.
  - cbn [Nat.add repeat app]. f_equal. f_equal. lia.
  - cbn [Nat.add repeat app]. rewrite blk_top.
    + f_equal. rewrite (IH (c + 1)%N) by lia. f_equal. f_equal. f_equal. lia.
    + exact H1.
    + assert (HL : forall a b, (LpN b <= LpN (a + b))%N).
      { induction a as [|a IHa]; intro b; [cbn; lia|]. cbn [Nat.add]. rewrite LpN_S. specialize (IHa b). lia. }
      specialize (HL m t). lia.
Qed.
Lemma cellsW_repA m w : cellsW (repeat lin3k_phi.pA m ++ w) = (N.of_nat m + cellsW w)%N.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repeat app cellsW ccl]. rewrite IH. lia. Qed.
