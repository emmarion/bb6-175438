From L3 Require lin3e101_i4chk.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e23_seq.
From L3 Require Import lin3e23_val3 lin3e22_val3.
From L3 Require Import lin3e70_step lin3e71_step lin3e56_k4 lin3e54_e3end lin3e58_e3hand lin3e69_inst  lin3e51_wakef lin3e98_inst lin3e106_ev lin3e74_rec lin3perf_ta lin3perf_eb.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
