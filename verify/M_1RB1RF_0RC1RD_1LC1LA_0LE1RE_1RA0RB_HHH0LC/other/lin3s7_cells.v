From L3 Require lin3s5_child.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition sOf (xm : bool) (LP rho : N) : N := if xm then rho + 1 else rho + LP + 1.
Definition xd (xm : bool) : nat := if xm then 1%nat else 0%nat.
Lemma phiON_sOf P xm rho : rho < LpN P ->
  phiON P (sOf xm (LpN P) rho) = (2 :: xd xm :: dg (blkN P rho) ++ [0])%nat.
Proof.
  intro H. pose proof (LpN_pos P). unfold phiON, sOf, xd. rewrite !blkFast_eq.
  destruct xm.
  - destruct (N.eqb_spec (rho + 1) 0); [lia|]. destruct (N.leb_spec (rho + 1) (LpN P)); [|lia].
    replace (rho + 1 - 1) with rho by lia. reflexivity.
  - destruct (N.eqb_spec (rho + LpN P + 1) 0); [lia|].
    destruct (N.leb_spec (rho + LpN P + 1) (LpN P)); [lia|].
    replace (rho + LpN P + 1 - LpN P - 1) with rho by lia. reflexivity.
Qed.
Lemma cellsD_app A B : lin3s5_child.cellsD (A ++ B) = (lin3s5_child.cellsD A + lin3s5_child.cellsD B)%nat.
Proof. induction A as [|d A IH]; cbn [app lin3s5_child.cellsD]; lia. Qed.
Lemma cellsD_dg w : N.of_nat (lin3s5_child.cellsD (dg w)) = 6 * N.of_nat (length w) + cellsW w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [dg length cellsW]. rewrite cellsD_app, Nat2N.inj_add, IH.
  rewrite Nat2N.inj_succ. destruct x; cbn [pdig lin3s5_child.cellsD ccl]; lia.
Qed.
Lemma cellsFN_O P s : cellsFN (FO P tE) s = lin3s5_child.cellsD (phiON P s).
Proof. rewrite lin3s5_child.cellsD_eq. reflexivity. Qed.
Lemma cellsFN_E P rho : cellsFN (FE P tE) rho = lin3s5_child.cellsD (phiEN P rho).
Proof. rewrite lin3s5_child.cellsD_eq. reflexivity. Qed.
Theorem cellsO_blk P xm rho : rho < LpN P ->
  N.of_nat (cellsFN (FO P tE) (sOf xm (LpN P) rho)) = 11 + N.of_nat (xd xm) + 6 * N.of_nat P + cellsW (blkN P rho).
Proof.
  intro H. rewrite cellsFN_O, phiON_sOf by exact H.
  change (2 :: xd xm :: dg (blkN P rho) ++ [0])%nat with ([2; xd xm] ++ dg (blkN P rho) ++ [0])%nat.
  rewrite !cellsD_app, !Nat2N.inj_add, cellsD_dg, blkN_length. cbn [lin3s5_child.cellsD]. lia.
Qed.
Theorem cellsE_blk P rho :
  N.of_nat (cellsFN (FE P tE) rho) = 8 + 6 * N.of_nat P + cellsW (blkN P rho).
Proof.
  rewrite cellsFN_E. unfold phiEN. rewrite blkFast_eq.
  change (2 :: dg (blkN P rho) ++ [0])%nat with ([2] ++ dg (blkN P rho) ++ [0])%nat.
  rewrite !cellsD_app, !Nat2N.inj_add, cellsD_dg, blkN_length. cbn [lin3s5_child.cellsD]. lia.
Qed.
Fixpoint nfrz (w : list ps) : N := match w with [] => 0 | x :: v => (if nfz x then 0 else 1) + nfrz v end.
Lemma cellsW_sD w : cellsW w + 2 * N.of_nat (length w) = sD w + 4 * nfrz w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [cellsW sD nfrz length]. rewrite Nat2N.inj_succ.
  destruct x; cbn [ccl dlt nfz]; lia.
Qed.
