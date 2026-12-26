(* lin3ya0_z_xq3_fastgen: lin3xq3_fastgen, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop.
From L3 Require lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests.
From L3 Require lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts.
From L3 Require lin3w48_c_w17_two lin3ya0_z_w48_c_w17_two.
From L3 Require lin3w48_c_w18_two lin3ya0_z_w48_c_w18_two.
From L3 Require lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require lin3xi2_num lin3ya0_z_xi2_num.
From L3 Require lin3xi2_reg lin3ya0_z_xi2_reg.
From L3 Require lin3xq3_reg lin3ya0_z_xq3_reg.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap lin3ya0_z_y03_gap.
From L3 Require lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3y03_num lin3ya0_z_y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_more lin3ya0_z_xg8_more.
From L3 Require Import lin3xg8_pow lin3ya0_z_xg8_pow.
From L3 Require Import lin3xg8_reg lin3ya0_z_xg8_reg.
From L3 Require Import lin3xg8_tac.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xq3_fastgen.
Local Open Scope Z_scope.
Definition q_w48_c_w11_tests_safeT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w11_tests.safeT] in lin3ya0_z_w48_c_w11_tests.safeT in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w11_tests_safeT_ok {wdt:lin3ya0_width.Width} (k j : nat) (H X : BinNums.Z) : q_w48_c_w11_tests_safeT k j H X=lin3ya0_z_w48_c_w11_tests.safeT k j H X.
Proof. unfold q_w48_c_w11_tests_safeT,lin3ya0_z_w48_c_w11_tests.safeT. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gU @q_w48_c_w11_tests_gU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_w48_c_w18_two_over3T {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w18_two.over3T] in lin3ya0_z_w48_c_w18_two.over3T in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.topU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.gD,lin3ya0_z_w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_c_w18_two_over3T_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_w48_c_w18_two_over3T k j U I X=lin3ya0_z_w48_c_w18_two.over3T k j U I X.
Proof. unfold q_w48_c_w18_two_over3T,lin3ya0_z_w48_c_w18_two.over3T. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topU @q_w48_c_w11_tests_topU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gD @q_w48_c_w11_tests_gD_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kL @q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_c_w17_two_underT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w17_two.underT] in lin3ya0_z_w48_c_w17_two.underT in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w17_two_underT_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_w48_c_w17_two_underT k j U I X=lin3ya0_z_w48_c_w17_two.underT k j U I X.
Proof. unfold q_w48_c_w17_two_underT,lin3ya0_z_w48_c_w17_two.underT. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gU @q_w48_c_w11_tests_gU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_num_cap5T {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_num.cap5T] in lin3ya0_z_xi2_num.cap5T in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xi2_num_cap5T_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_xi2_num_cap5T k j U I X=lin3ya0_z_xi2_num.cap5T k j U I X.
Proof. unfold q_xi2_num_cap5T,lin3ya0_z_xi2_num.cap5T. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gU @q_w48_c_w11_tests_gU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_w48_c_w11_tests_highT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w11_tests.highT] in lin3ya0_z_w48_c_w11_tests.highT in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.topU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.gD,lin3ya0_z_w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_c_w11_tests_highT_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_w48_c_w11_tests_highT k j U I X=lin3ya0_z_w48_c_w11_tests.highT k j U I X.
Proof. unfold q_w48_c_w11_tests_highT,lin3ya0_z_w48_c_w11_tests.highT. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topU @q_w48_c_w11_tests_topU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gD @q_w48_c_w11_tests_gD_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kL @q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_c_w11_tests_zeroT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w11_tests.zeroT] in lin3ya0_z_w48_c_w11_tests.zeroT in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3ya0_z_w48_c_w11_tests.lxU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_w48_c_w11_tests_lxU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w11_tests_zeroT_ok {wdt:lin3ya0_width.Width} (k j : nat) (U X : BinNums.Z) : q_w48_c_w11_tests_zeroT k j U X=lin3ya0_z_w48_c_w11_tests.zeroT k j U X.
Proof. unfold q_w48_c_w11_tests_zeroT,lin3ya0_z_w48_c_w11_tests.zeroT. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @zpUq @zpUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_lxU @q_w48_c_w11_tests_lxU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_num_zeroRowT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_num.zeroRowT] in lin3ya0_z_xi2_num.zeroRowT in let b:=eval pattern lin3ya0_z_w48_c_w11_tests.safeT,lin3ya0_z_w48_c_w18_two.over3T,lin3ya0_z_w48_c_w17_two.underT,lin3ya0_z_xi2_num.cap5T,lin3ya0_z_w48_c_w11_tests.highT,lin3ya0_z_w48_c_w11_tests.zeroT in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_w11_tests_safeT q_w48_c_w18_two_over3T q_w48_c_w17_two_underT q_xi2_num_cap5T q_w48_c_w11_tests_highT q_w48_c_w11_tests_zeroT) in exact r end).
Lemma q_xi2_num_zeroRowT_ok {wdt:lin3ya0_width.Width} (k : nat) (U M X : BinNums.Z) : q_xi2_num_zeroRowT k U M X=lin3ya0_z_xi2_num.zeroRowT k U M X.
Proof. unfold q_xi2_num_zeroRowT,lin3ya0_z_xi2_num.zeroRowT. cbv zeta. rewrite (q_w48_c_w11_tests_safeT_ok k 0 (U-1) X),(q_w48_c_w18_two_over3T_ok k 0 U (U/2) X),(q_w48_c_w17_two_underT_ok k 0 U (U/2) X),(q_xi2_num_cap5T_ok k 0 U (U/2) X),(q_w48_c_w11_tests_highT_ok k 0 (U+1) ((U+1)/2) X),(q_w48_c_w11_tests_highT_ok k 0 (U+1) ((U+1)/2-2) X),(q_w48_c_w11_tests_zeroT_ok k 0 (M-1) X). reflexivity. Qed.
Definition q_xq3_reg_kidZ {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xq3_reg.kidZ] in lin3ya0_z_xq3_reg.kidZ in let b:=eval pattern lin3ya0_z_y03_num.stopT,lin3ya0_z_y03_num.rootT,lin3ya0_z_y03_gap.gapT,lin3ya0_z_xi2_num.zeroRowT,lin3ya0_z_w48_c_w11_tests.zeroT,lin3ya0_z_w48_fast.restF in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_y03_gap_gapT q_xi2_num_zeroRowT q_w48_c_w11_tests_zeroT q_w48_fast_restF) in exact r end).
Lemma q_xq3_reg_kidZ_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xq3_reg_kidZ n0 z r=lin3ya0_z_xq3_reg.kidZ n0 z r.
Proof. unfold q_xq3_reg_kidZ,lin3ya0_z_xq3_reg.kidZ. cbv zeta.
 rewrite (q_y03_num_stopT_ok (lin3e221_loop.level (S n0)) lin3y03_num.Wide (lin3y03_level.gQ r)),(q_y03_num_rootT_ok (lin3e221_loop.level (S n0)) (lin3y03_level.gR r) (lin3y03_level.gC r)),(q_y03_gap_gapT_ok (lin3e221_loop.level (S n0)) (lin3y03_level.gC r)).
 rewrite (q_xi2_num_zeroRowT_ok (lin3e221_loop.level (S n0)) (lin3y03_level.row 0 r)).
 rewrite (q_w48_c_w11_tests_zeroT_ok (lin3e221_loop.level (S n0)) 1 ((lin3y03_level.row 0 r-9)/4)).
 rewrite q_w48_fast_restF_ok. reflexivity. Qed.
