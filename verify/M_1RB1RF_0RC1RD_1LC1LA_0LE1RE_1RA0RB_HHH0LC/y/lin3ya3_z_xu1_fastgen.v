(* lin3ya3_z_xu1_fastgen: lin3xu1_fastgen over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3ya3_z_exv_num.
From L3 Require lin3ya0_z_w48_c_w11_tests.
From L3 Require lin3ya0_z_w48_c_w18_two.
From L3 Require lin3ya0_z_w48_fast.
From L3 Require lin3xe2_num.
From L3 Require lin3ya0_z_xi2_num.
From L3 Require lin3xs4_reg lin3ya3_z_xs4_reg.
From L3 Require lin3ya3_z_xu1_four.
From L3 Require lin3y03_num lin3ya0_z_y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_more lin3ya0_z_xg8_more.
From L3 Require Import lin3xg8_pow lin3ya0_z_xg8_pow.
From L3 Require Import lin3xg8_reg lin3ya0_z_xg8_reg.
From L3 Require Import lin3xm2_fastgen lin3ya0_z_xm2_fastgen.
From L3 Require Import lin3xs4_fast lin3ya3_z_xs4_fast.
From L3 Require Import lin3xg8_tac.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu1_fastgen.
Local Open Scope Z_scope.
Definition q_xu1_four_occThreeM {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xu1_four.occThreeM] in lin3ya3_z_xu1_four.occThreeM in let b:=eval pattern lin3ya0_z_y03_num.rootT,lin3ya3_z_xs4_reg.secT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_rootT q_xs4_reg_secT) in exact r end).
Lemma q_xu1_four_occThreeM_ok {wdt:lin3ya0_width.Width} (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xu1_four_occThreeM k X r C F U kd=lin3ya3_z_xu1_four.occThreeM k X r C F U kd.
Proof. unfold q_xu1_four_occThreeM,lin3ya3_z_xu1_four.occThreeM. cbv zeta. destruct kd,r;eqs ltac:(lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xs4_reg_secT @q_xs4_reg_secT_ok). Qed.
Definition q_xu1_four_occM {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xu1_four.occM] in lin3ya3_z_xu1_four.occM in let b:=eval pattern lin3ya3_z_xs4_reg.occOne,lin3ya3_z_xu1_four.occThreeM in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xs4_reg_occOne q_xu1_four_occThreeM) in exact r end).
Lemma q_xu1_four_occM_ok {wdt:lin3ya0_width.Width} (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xu1_four_occM one k X r C F U kd=lin3ya3_z_xu1_four.occM one k X r C F U kd.
Proof. unfold q_xu1_four_occM,lin3ya3_z_xu1_four.occM. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xs4_reg_occOne @q_xs4_reg_occOne_ok;lin3ya0_width.swap @q_xu1_four_occThreeM @q_xu1_four_occThreeM_ok). Qed.
Definition q_xu1_four_headM {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xu1_four.headM] in lin3ya3_z_xu1_four.headM in let b:=eval pattern lin3ya0_z_y03_num.rootT,lin3ya3_z_xs4_reg.secT,lin3ya3_z_xu1_four.occM in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_rootT q_xs4_reg_secT q_xu1_four_occM) in exact r end).
Lemma q_xu1_four_headM_ok {wdt:lin3ya0_width.Width} (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xu1_four_headM one k X r C F U kd=lin3ya3_z_xu1_four.headM one k X r C F U kd.
Proof. unfold q_xu1_four_headM,lin3ya3_z_xu1_four.headM. cbv zeta. idtac;eqs ltac:(lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xs4_reg_secT @q_xs4_reg_secT_ok;lin3ya0_width.swap @q_xu1_four_occM @q_xu1_four_occM_ok). Qed.
Definition q_exv_num_zeroRowS {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_exv_num.zeroRowS] in lin3ya3_z_exv_num.zeroRowS in let b:=eval pattern lin3ya0_z_w48_c_w11_tests.safeT,lin3ya0_z_w48_c_w18_two.over3T,lin3ya0_z_xi2_num.cap5T in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_w11_tests_safeT q_w48_c_w18_two_over3T q_xi2_num_cap5T) in exact r end).
Lemma q_exv_num_zeroRowS_ok {wdt:lin3ya0_width.Width} (k : nat) (U M X : BinNums.Z) : q_exv_num_zeroRowS k U M X=lin3ya3_z_exv_num.zeroRowS k U M X.
Proof. unfold q_exv_num_zeroRowS,lin3ya3_z_exv_num.zeroRowS. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_c_w11_tests_safeT @q_w48_c_w11_tests_safeT_ok;lin3ya0_width.swap @q_w48_c_w18_two_over3T @q_w48_c_w18_two_over3T_ok;lin3ya0_width.swap @q_xi2_num_cap5T @q_xi2_num_cap5T_ok). Qed.
Definition q_xu1_four_zeroT2M {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xu1_four.zeroT2M] in lin3ya3_z_xu1_four.zeroT2M in let b:=eval pattern lin3ya3_z_exv_num.zeroRowS,lin3ya0_z_w48_fast.restF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_exv_num_zeroRowS q_w48_fast_restF) in exact r end).
Lemma q_xu1_four_zeroT2M_ok {wdt:lin3ya0_width.Width} (k z : nat) (X F U2 : BinNums.Z) (rows : list (prod BinNums.Z lin3xe2_num.rkind)) : q_xu1_four_zeroT2M k z X F U2 rows=lin3ya3_z_xu1_four.zeroT2M k z X F U2 rows.
Proof. unfold q_xu1_four_zeroT2M,lin3ya3_z_xu1_four.zeroT2M. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_exv_num_zeroRowS @q_exv_num_zeroRowS_ok;lin3ya0_width.swap @q_w48_fast_restF @q_w48_fast_restF_ok). Qed.
Definition q_xu1_four_zeroPartM {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xu1_four.zeroPartM] in lin3ya3_z_xu1_four.zeroPartM in let b:=eval pattern lin3ya0_z_y03_num.rootT,lin3ya3_z_xu1_four.zeroT2M in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_rootT q_xu1_four_zeroT2M) in exact r end).
Lemma q_xu1_four_zeroPartM_ok {wdt:lin3ya0_width.Width} (k z : nat) (X F : BinNums.Z) (t : lin3xs4_reg.ProdLevel) : q_xu1_four_zeroPartM k z X F t=lin3ya3_z_xu1_four.zeroPartM k z X F t.
Proof. unfold q_xu1_four_zeroPartM,lin3ya3_z_xu1_four.zeroPartM. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xu1_four_zeroT2M @q_xu1_four_zeroT2M_ok). Qed.
Definition q_xu1_four_partsM {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xu1_four.partsM] in lin3ya3_z_xu1_four.partsM in let b:=eval pattern lin3ya3_z_xu1_four.headM,lin3ya3_z_xs4_reg.tailT,lin3ya3_z_xu1_four.zeroPartM in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xu1_four_headM q_xs4_reg_tailT q_xu1_four_zeroPartM) in exact r end).
Lemma q_xu1_four_partsM_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (one : bool) (t : lin3xs4_reg.ProdLevel) : q_xu1_four_partsM n0 z one t=lin3ya3_z_xu1_four.partsM n0 z one t.
Proof. unfold q_xu1_four_partsM,lin3ya3_z_xu1_four.partsM. cbv zeta. destruct (snd (lin3xs4_reg.pTwo t));eqs ltac:(lin3ya0_width.swap @q_xu1_four_headM @q_xu1_four_headM_ok;lin3ya0_width.swap @q_xs4_reg_tailT @q_xs4_reg_tailT_ok;lin3ya0_width.swap @q_xu1_four_zeroPartM @q_xu1_four_zeroPartM_ok). Qed.
