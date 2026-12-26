From L3 Require lin3e101_i4chk lin3e53_q3d lin3e58_e3hand lin3e76_inst lin3e81_inst.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e98_inst lin3e54_e3end lin3e106_link.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_ind lin3e36_res lin3e69_inst lin3e53_e3 lin3e51_wakef lin3e106_ev lin3e72_join lin3e96_ind lin3e112_cls lin3e112_join lin3e74_rec lin3e96_inst lin3e106_i4 lin3e109_inst lin3perf_ta.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma LamE_setM m0 l a b g I : LamE m0 (setM l a b) g I = LamE m0 l g I.
Proof.
  unfold LamE, ZcE, ClE, KspE. rewrite tAzE_setM, lin3e81_inst.setM_kOf, lin3e81_inst.setM_lp. destruct l. reflexivity.
Qed.
Lemma q1 : qE 1 = 3923%nat.
Proof. rewrite seq1_eq, lin3e81_inst.setM_lp, (proj1 lin3e76_inst.f4). reflexivity. Qed.
Lemma bneed4_le : (bneed 1959 <= z3_g2)%N.
Proof. apply N.leb_le. vm_compute. reflexivity. Qed.
Theorem l4_Lam Fb1 : LamL 1 Fb1 = lin3e101_i4chk.LamC lin3e58_e3hand.e3_Zc.
Proof.
  rewrite (lin3e98_inst.VE_num 2 (seqL 1) (FbStop 1 Fb1) (le_n 2) eq_refl (memo_seq_closed 1) (FbStop_real 1 Fb1 eq_refl)).
  rewrite seq1_eq, LamE_setM, !lin3e81_inst.setM_kOf, !lin3e81_inst.setM_lp, lin3e69_inst.kOf4, (proj1 lin3e76_inst.f4).
  change (2 + 2)%nat with 4%nat. change (486 - i0K 4)%nat with 482%nat. change (P0K 4) with 1959%nat.
  rewrite l4_g, <- (Z_N_nat (Z.of_N z3_g2)), N2Z.id, <- N2Z.inj_sub by exact bneed4_le. rewrite <- I4_num. exact l4_LamE.
Qed.
Lemma gap4_num : lin3e101_i4chk.tA4 + 3 * lin3e101_i4chk.LamC lin3e58_e3hand.e3_Zc - 9 * 3923 + 1 = Z.of_N (lin3e53_e3.e3_mp0 - 2).
Proof.
  pose proof lin3e71_step.real4r as (_ & HN & HL & _). unfold lin3e101_i4chk.LamC. rewrite <- l4_ZcE. unfold ZcE, ClE. rewrite (KspE_short 2 lin3e56_k4.lv4 (le_n 2) eq_refl HN HL), N_nat_Z, I4_num, kOf4.
  rewrite <- tA_lv4, (tAzE_short 2 lin3e56_k4.lv4 (le_n 2) eq_refl HN HL).
  apply Z.eqb_eq. vm_cast_no_check (eq_refl true).
Qed.
Theorem l4_gap Fb1 : aEB 1 Fb1 = Z.of_N (lin3e53_e3.e3_mp0 - 2).
Proof.
  destruct (aEB_closed 1 Fb1 eq_refl) as [E _]. rewrite E, l4_Lam, q1, seq1_eq, tAzE_setM, tA_lv4. exact gap4_num.
Qed.
Theorem l4_Fb0 Fb1 : Fb0of 1 (aEBN 1 Fb1) = lin3e53_q3d.q3_Fb.
Proof. rewrite l4_gap, N2Z.id. exact e3_Fb0. Qed.
