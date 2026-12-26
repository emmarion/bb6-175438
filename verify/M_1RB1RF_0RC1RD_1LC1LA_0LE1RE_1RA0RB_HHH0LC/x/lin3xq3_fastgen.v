(* lin3xq3_fastgen (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xq3_reg.kidZ.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  8 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3w48_c_w11_tests.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_c_w17_two.
From L3 Require lin3w48_c_w18_two.
From L3 Require lin3w48_fast.
From L3 Require lin3w48_pow.
From L3 Require lin3xi2_num.
From L3 Require lin3xi2_reg.
From L3 Require lin3xq3_reg.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_w48_c_w11_tests_safeT := ltac:(let b:=eval cbv delta [lin3w48_c_w11_tests.safeT] in lin3w48_c_w11_tests.safeT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w11_tests_safeT_ok (k j : nat) (H X : BinNums.Z) : q_w48_c_w11_tests_safeT k j H X=lin3w48_c_w11_tests.safeT k j H X.
Proof. unfold q_w48_c_w11_tests_safeT,lin3w48_c_w11_tests.safeT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_w48_c_w18_two_over3T := ltac:(let b:=eval cbv delta [lin3w48_c_w18_two.over3T] in lin3w48_c_w18_two.over3T in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.topU,lin3w48_pow.mulD,lin3w48_c_w11_tests.gD,lin3w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_c_w18_two_over3T_ok (k j : nat) (U I X : BinNums.Z) : q_w48_c_w18_two_over3T k j U I X=lin3w48_c_w18_two.over3T k j U I X.
Proof. unfold q_w48_c_w18_two_over3T,lin3w48_c_w18_two.over3T. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_topU_ok,?mulDq_ok,?q_w48_c_w11_tests_gD_ok,?q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_c_w17_two_underT := ltac:(let b:=eval cbv delta [lin3w48_c_w17_two.underT] in lin3w48_c_w17_two.underT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w17_two_underT_ok (k j : nat) (U I X : BinNums.Z) : q_w48_c_w17_two_underT k j U I X=lin3w48_c_w17_two.underT k j U I X.
Proof. unfold q_w48_c_w17_two_underT,lin3w48_c_w17_two.underT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_num_cap5T := ltac:(let b:=eval cbv delta [lin3xi2_num.cap5T] in lin3xi2_num.cap5T in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xi2_num_cap5T_ok (k j : nat) (U I X : BinNums.Z) : q_xi2_num_cap5T k j U I X=lin3xi2_num.cap5T k j U I X.
Proof. unfold q_xi2_num_cap5T,lin3xi2_num.cap5T. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_w48_c_w11_tests_highT := ltac:(let b:=eval cbv delta [lin3w48_c_w11_tests.highT] in lin3w48_c_w11_tests.highT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.topU,lin3w48_pow.mulD,lin3w48_c_w11_tests.gD,lin3w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_c_w11_tests_highT_ok (k j : nat) (U I X : BinNums.Z) : q_w48_c_w11_tests_highT k j U I X=lin3w48_c_w11_tests.highT k j U I X.
Proof. unfold q_w48_c_w11_tests_highT,lin3w48_c_w11_tests.highT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_topU_ok,?mulDq_ok,?q_w48_c_w11_tests_gD_ok,?q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_c_w11_tests_zeroT := ltac:(let b:=eval cbv delta [lin3w48_c_w11_tests.zeroT] in lin3w48_c_w11_tests.zeroT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3w48_c_w11_tests.lxU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_w48_c_w11_tests_lxU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w11_tests_zeroT_ok (k j : nat) (U X : BinNums.Z) : q_w48_c_w11_tests_zeroT k j U X=lin3w48_c_w11_tests.zeroT k j U X.
Proof. unfold q_w48_c_w11_tests_zeroT,lin3w48_c_w11_tests.zeroT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok,?q_w48_c_w11_tests_lxU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_num_zeroRowT := ltac:(let b:=eval cbv delta [lin3xi2_num.zeroRowT] in lin3xi2_num.zeroRowT in let b:=eval pattern lin3w48_c_w11_tests.safeT,lin3w48_c_w18_two.over3T,lin3w48_c_w17_two.underT,lin3xi2_num.cap5T,lin3w48_c_w11_tests.highT,lin3w48_c_w11_tests.zeroT in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_w11_tests_safeT q_w48_c_w18_two_over3T q_w48_c_w17_two_underT q_xi2_num_cap5T q_w48_c_w11_tests_highT q_w48_c_w11_tests_zeroT) in exact r end).
Lemma q_xi2_num_zeroRowT_ok (k : nat) (U M X : BinNums.Z) : q_xi2_num_zeroRowT k U M X=lin3xi2_num.zeroRowT k U M X.
Proof. unfold q_xi2_num_zeroRowT,lin3xi2_num.zeroRowT. cbv zeta. rewrite (q_w48_c_w11_tests_safeT_ok k 0 (U-1) X),(q_w48_c_w18_two_over3T_ok k 0 U (U/2) X),(q_w48_c_w17_two_underT_ok k 0 U (U/2) X),(q_xi2_num_cap5T_ok k 0 U (U/2) X),(q_w48_c_w11_tests_highT_ok k 0 (U+1) ((U+1)/2) X),(q_w48_c_w11_tests_highT_ok k 0 (U+1) ((U+1)/2-2) X),(q_w48_c_w11_tests_zeroT_ok k 0 (M-1) X). reflexivity. Qed.
Definition q_xq3_reg_kidZ := ltac:(let b:=eval cbv delta [lin3xq3_reg.kidZ] in lin3xq3_reg.kidZ in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3y03_gap.gapT,lin3xi2_num.zeroRowT,lin3w48_c_w11_tests.zeroT,lin3w48_fast.restF in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_y03_gap_gapT q_xi2_num_zeroRowT q_w48_c_w11_tests_zeroT q_w48_fast_restF) in exact r end).
Lemma q_xq3_reg_kidZ_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xq3_reg_kidZ n0 z r=lin3xq3_reg.kidZ n0 z r.
Proof. unfold q_xq3_reg_kidZ,lin3xq3_reg.kidZ. cbv zeta.
 rewrite (q_y03_num_stopT_ok (lin3e221_loop.level (S n0)) lin3y03_num.Wide (lin3y03_level.gQ r)),(q_y03_num_rootT_ok (lin3e221_loop.level (S n0)) (lin3y03_level.gR r) (lin3y03_level.gC r)),(q_y03_gap_gapT_ok (lin3e221_loop.level (S n0)) (lin3y03_level.gC r)).
 rewrite (q_xi2_num_zeroRowT_ok (lin3e221_loop.level (S n0)) (lin3y03_level.row 0 r)).
 rewrite (q_w48_c_w11_tests_zeroT_ok (lin3e221_loop.level (S n0)) 1 ((lin3y03_level.row 0 r-9)/4)).
 rewrite q_w48_fast_restF_ok. reflexivity. Qed.
