(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c0_to_c0_closure e101_to_e121_lev e109_to_e109_inst e22_to_e122_dig e22_to_e55_even e23_to_e56_k5 e25_to_e74_c0 e52_to_e53_q3
 e54_to_e121_law e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e77_to_perf_ta e79_to_e455_front e84_to_zq_form e98_to_e130_ind.
From L3 Require lin3e101_i4chk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e58_e3hand.
Import lin3t_round lin3b1_jump lin3e54_e3end lin3e58_eb.
Local Open Scope N_scope.
Definition getO {A} (d : A) (r : option A) : A := match r with Some x => x | None => d end.
Definition e3_h : N := 0x1d6eafa43fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbe44c3a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057a45080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c008c3a1a6666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666a679.
Notation e3_Zc := (fst (getO (0, 0) (ebF (FE 3923 t1, y3_s, y3_n) y3_G e3_h))).
End lin3e58_e3hand.

Module lin3e106_i4.
Import lin3e23_seq lin3e23_val3 lin3e22_val3 lin3e70_step lin3e71_step lin3e56_k4 lin3e54_e3end lin3e58_e3hand lin3e69_inst lin3e51_wakef lin3e98_inst
 lin3e106_ev lin3e74_rec lin3perf_ta lin3perf_eb.
Local Notation F4 := (FbQ 978 c_e3 K_e3 4 gA_e3 gB_e3 0 Fb_e3 486).
Lemma I4_num : I4 = VEn 2 978 486 - Z.of_N (z3_g2 - bneed 1959).
Proof. unfold I4. rewrite (VE_num 2 lv4 F4 (le_n 2) eq_refl real4r HF4), kOf4. reflexivity. Qed.
Theorem l4_ZcE : ZcE 2 lv4 (N.to_nat z3_g2) I4 = Z.of_N lin3e58_e3hand.e3_Zc.
Proof.
  pose proof real4r as (_ & HN & HL & _). unfold ZcE, ClE. rewrite (KspE_short 2 lv4 (le_n 2) eq_refl HN HL), N_nat_Z, I4_num, kOf4. rewrite <- ebW_eq. apply Z.eqb_eq. vm_cast_no_check (eq_refl true).
Time Qed.
Lemma tAzE_setM l a b : tAzE (setM l a b) = tAzE l.
Proof. destruct l. reflexivity. Qed.
Lemma tA_lv4 : tAzE lv4 = lin3e101_i4chk.tA4.
Proof. rewrite <- (tAzE_setM lv4 0 0). exact lin3e101_i4chk.tA4_eq. Qed.
Theorem l4_LamE : LamE 2 lv4 (N.to_nat z3_g2) I4 = lin3e101_i4chk.LamC lin3e58_e3hand.e3_Zc.
Proof. unfold LamE, lin3e101_i4chk.LamC. Time rewrite l4_ZcE. Time rewrite tA_lv4. Time reflexivity. Time Qed.
End lin3e106_i4.

Module lin3e112_i4.
Import Znumtheory Zpow_facts lin3e98_inst lin3e54_e3end lin3e106_link lin3e35_kap lin3e72_ind lin3e36_res lin3e69_inst lin3e53_e3 lin3e51_wakef
 lin3e106_ev lin3e72_join lin3e96_ind lin3e112_cls lin3e112_join lin3e74_rec lin3e96_inst lin3e106_i4 lin3e109_inst lin3perf_ta.
Local Open Scope Z_scope.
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
End lin3e112_i4.
