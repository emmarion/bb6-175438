(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e101_to_e106_link e106_to_e106_i4 e112_to_e216_room e17_to_e54_endl e21_to_e196_balance e50_to_e54_e3end e53_to_e231_rear
 e56_to_e84_odd e57_to_e96_inst e74_to_e96_ind e77_to_e98_inst e98_to_e106_ev.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e109_inst.
Import Znumtheory Zpow_facts lin3e109_cst lin3e54_e3end.
Local Open Scope Z_scope.
Lemma l4_g : gOf 4 482 = Z.of_N z3_g2.
Proof. apply Z.eqb_eq. vm_compute. reflexivity. Qed.
End lin3e109_inst.

Module lin3e112_i4.
Import Znumtheory Zpow_facts lin3e98_inst lin3e54_e3end lin3e106_link lin3e35_kap lin3e72_ind lin3e36_res lin3e53_e3 lin3e51_wakef lin3e106_ev
 lin3e72_join lin3e96_ind lin3e112_cls lin3e112_join lin3e74_rec lin3e96_inst lin3e106_i4 lin3e109_inst lin3perf_ta.
Local Open Scope Z_scope.
Lemma q1 : qE 1 = 3923%nat.
Proof. reflexivity. Qed.
Lemma bneed4_le : (bneed 1959 <= z3_g2)%N.
Proof. apply N.leb_le. vm_compute. reflexivity. Qed.
Theorem l4_Lam Fb1 : LamL 1 Fb1 = lin3e101_i4chk.LamC lin3e58_e3hand.e3_Zc.
Proof.
  rewrite (lin3e98_inst.VE_num 2 (seqL 1) (FbStop 1 Fb1) (le_n 2) eq_refl (memo_seq_closed 1) (FbStop_real 1 Fb1 eq_refl)).
  change (seqL 1) with lin3e56_k4.lv4. rewrite kOf4.
  change (2 + 2)%nat with 4%nat. change (486 - i0K 4)%nat with 482%nat. change (P0K 4) with 1959%nat.
  rewrite l4_g, <- (Z_N_nat (Z.of_N z3_g2)), N2Z.id, <- N2Z.inj_sub by exact bneed4_le. exact l4_LamE.
Qed.
Lemma gap4_num : lin3e101_i4chk.tA4 + 3 * lin3e101_i4chk.LamC lin3e58_e3hand.e3_Zc - 9 * 3923 + 1 = Z.of_N (lin3e53_e3.e3_mp0 - 2).
Proof.
  pose proof real4r as (_ & HN & HL & _). unfold lin3e101_i4chk.LamC. rewrite <- l4_ZcE. unfold ZcE, ClE. rewrite (KspE_short 2 lin3e56_k4.lv4 (le_n 2) eq_refl HN HL), N_nat_Z, kOf4.
  rewrite <- lin3e101_i4chk.tA4_eq, (tAzE_short 2 lin3e56_k4.lv4 (le_n 2) eq_refl HN HL).
  apply Z.eqb_eq. vm_cast_no_check (eq_refl true).
Qed.
Theorem l4_gap Fb1 : aEB 1 Fb1 = Z.of_N (lin3e53_e3.e3_mp0 - 2).
Proof.
  destruct (aEB_closed 1 Fb1 eq_refl) as [E _]. rewrite E, l4_Lam, q1.
  change (seqL 1) with lin3e56_k4.lv4. rewrite lin3e101_i4chk.tA4_eq. exact gap4_num.
Qed.
Theorem l4_Fb0 Fb1 : Fb0of 1 (aEBN 1 Fb1) = lin3e53_q3d.q3_Fb.
Proof. rewrite l4_gap, N2Z.id. exact e3_Fb0. Qed.
End lin3e112_i4.
