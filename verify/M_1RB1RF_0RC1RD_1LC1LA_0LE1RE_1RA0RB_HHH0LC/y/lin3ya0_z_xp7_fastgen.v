(* lin3ya0_z_xp7_fastgen: lin3xp7_fastgen, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_pass lin3xs6_z_ex4_pass.
From L3 Require lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests.
From L3 Require lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require lin3xh1_reg lin3ya0_z_xh1_reg.
From L3 Require lin3xi2_gone lin3ya0_z_xi2_gone.
From L3 Require lin3xi2_num lin3ya0_z_xi2_num.
From L3 Require lin3xp7_gone lin3ya0_z_xp7_gone.
From L3 Require lin3xp7_reg lin3ya0_z_xp7_reg.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3y03_num lin3ya0_z_y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_more lin3ya0_z_xg8_more.
From L3 Require Import lin3xg8_pow lin3ya0_z_xg8_pow.
From L3 Require Import lin3xg8_reg lin3ya0_z_xg8_reg.
From L3 Require Import lin3xg8_tac.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xp7_fastgen.
Local Open Scope Z_scope.
Definition q_xi2_gone_apT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_gone.apT] in lin3ya0_z_xi2_gone.apT in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.topU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.gD,lin3ya0_z_w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_xi2_gone_apT_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_xi2_gone_apT k j U I X=lin3ya0_z_xi2_gone.apT k j U I X.
Proof. unfold q_xi2_gone_apT,lin3ya0_z_xi2_gone.apT. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topU @q_w48_c_w11_tests_topU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gD @q_w48_c_w11_tests_gD_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kL @q_w48_c_w11_tests_kL_ok). Qed.
Definition q_xi2_gone_cap64T {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_gone.cap64T] in lin3ya0_z_xi2_gone.cap64T in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xi2_gone_cap64T_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_xi2_gone_cap64T k j U I X=lin3ya0_z_xi2_gone.cap64T k j U I X.
Proof. unfold q_xi2_gone_cap64T,lin3ya0_z_xi2_gone.cap64T. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gU @q_w48_c_w11_tests_gU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_num_cap5T {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_num.cap5T] in lin3ya0_z_xi2_num.cap5T in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xi2_num_cap5T_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_xi2_num_cap5T k j U I X=lin3ya0_z_xi2_num.cap5T k j U I X.
Proof. unfold q_xi2_num_cap5T,lin3ya0_z_xi2_num.cap5T. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gU @q_w48_c_w11_tests_gU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xp7_gone_goneTwoT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xp7_gone.goneTwoT] in lin3ya0_z_xp7_gone.goneTwoT in let b:=eval pattern lin3ya0_z_xi2_gone.apT,lin3ya0_z_xi2_gone.cap64T,lin3ya0_z_xi2_num.cap5T in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_gone_apT q_xi2_gone_cap64T q_xi2_num_cap5T) in exact r end).
Lemma q_xp7_gone_goneTwoT_ok {wdt:lin3ya0_width.Width} (k : nat) (H X : BinNums.Z) : q_xp7_gone_goneTwoT k H X=lin3ya0_z_xp7_gone.goneTwoT k H X.
Proof. unfold q_xp7_gone_goneTwoT,lin3ya0_z_xp7_gone.goneTwoT. cbv zeta.
 rewrite (q_xi2_gone_apT_ok k 0 H 0 X),(q_xi2_gone_cap64T_ok k 0 H 0 X),(q_xi2_num_cap5T_ok k 0 (H-1) 0 X),(q_xi2_num_cap5T_ok k 0 (H-1) 1 X). reflexivity. Qed.
Definition q_xp7_reg_highGoneT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xp7_reg.highGoneT] in lin3ya0_z_xp7_reg.highGoneT in let b:=eval pattern lin3ya0_z_xp7_gone.goneTwoT,lin3ya0_z_y03_level.commonT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xp7_gone_goneTwoT q_y03_level_commonT) in exact r end).
Lemma q_xp7_reg_highGoneT_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xp7_reg_highGoneT n0 z r=lin3ya0_z_xp7_reg.highGoneT n0 z r.
Proof. unfold q_xp7_reg_highGoneT,lin3ya0_z_xp7_reg.highGoneT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xp7_gone_goneTwoT @q_xp7_gone_goneTwoT_ok;lin3ya0_width.swap @q_y03_level_commonT @q_y03_level_commonT_ok). Qed.
