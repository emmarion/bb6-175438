From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e58_eb lin3e35_kap lin3r20_round.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cOvn_gen n : Z.of_nat (lin3e58_eb.cOvn (S n)) + Z.of_N (kapG 1 n) = 2 + Z.of_N (kapG 1 (S n)).
Proof.
  pose proof (lin3e58_eb.cOvn_spec (S n)) as HO. apply roundT_cells in HO. rewrite !rl_enc in HO.
  unfold phiE in HO. cbn [dsum length tlen tc] in HO. rewrite !dsum_app, !length_app, !len_dg in HO. cbn [dsum length] in HO.
  pose proof (blkN_eq (S n) 0) as B0. pose proof (blkN_eq (S n) (Lp (S n) - 1)) as B1.
  pose proof (LpN_eq (S n)) as EL. pose proof (LpN_pos (S n)) as HLp.
  replace (N.of_nat (Lp (S n) - 1)) with (LpN (S n) - 1)%N in B1 by lia. change (N.of_nat 0) with 0%N in B0.
  rewrite <- B0, <- B1 in HO. rewrite !blkN_length in HO.
  pose proof (dsum_dg (blkN (S n) 0)) as D0. pose proof (dsum_dg (blkN (S n) (LpN (S n) - 1))) as D1.
  unfold kapG. set (w1 := blkN (S n) (LpN (S n) - 1)) in *.
  cbn [blkN N.eqb] in D0. cbv zeta in D0. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl] in D0.
  cbn [blkN N.eqb] in HO. cbv zeta in HO. lia.
Qed.
Section KapQ.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let k := (ka - 1)%nat.
Let P0 := P0K ka.
Let q := (2 * P0 + 5)%nat.
Local Open Scope N_scope.
Theorem kap2_P0 : kapG 2 P0 = N.of_nat P0.
Proof using Hk.
  rewrite (kapB_fam k 2 P0 1) by (unfold P0, P0K, lK; fold k; lia).
  rewrite tail1 by (unfold k; lia). unfold P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap2_q : kapG 2 q = N.of_nat q.
Proof using Hk.
  rewrite (kapP_fam k 2 q 0) by (unfold q, P0, P0K, lK; fold k; lia).
  rewrite tail0. unfold q, P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_q : kapG 1 q = N.of_nat q - 1.
Proof using Hk.
  rewrite (kapP_fam k 1 q 1) by (unfold q, P0, P0K, lK; fold k; lia).
  rewrite tail1 by (unfold k; lia). unfold q, P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_Sq : kapG 1 (S q) = N.of_nat q + 1.
Proof using Hk.
  rewrite (kapP_fam k 1 (S q) 0) by (unfold q, P0, P0K, lK; fold k; lia).
  rewrite tail0. unfold q, P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem gB_Sq0 : gB (S q) 0 = N.of_nat q + 1.
Proof using Hk.
  unfold gB. rewrite blkS_0. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl]. pose proof kap1_q as E. unfold kapG in E. rewrite E.
  unfold q, P0, P0K. lia.
Qed.
Theorem cOvN_Sq : lin3e58_eb.cOvN (S q) = 4.
Proof using Hk.
  rewrite lin3e58_eb.cOvN_eq. pose proof (cOvn_gen q) as E. rewrite kap1_q, kap1_Sq in E.
  assert (1 <= N.of_nat q) by (unfold q; lia). lia.
Qed.
End KapQ.
