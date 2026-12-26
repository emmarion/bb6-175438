(* lin3xp7_fastgen (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xp7_reg.highGoneT.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  5 definitions (the proof of q_xp7_gone_goneTwoT_ok was rewritten by hand: the generated tactic did not return).  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_pass.
From L3 Require lin3w48_c_w11_tests.
From L3 Require lin3w48_fast.
From L3 Require lin3w48_pow.
From L3 Require lin3xh1_reg.
From L3 Require lin3xi2_gone.
From L3 Require lin3xi2_num.
From L3 Require lin3xp7_gone.
From L3 Require lin3xp7_reg.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xi2_gone_apT := ltac:(let b:=eval cbv delta [lin3xi2_gone.apT] in lin3xi2_gone.apT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.topU,lin3w48_pow.mulD,lin3w48_c_w11_tests.gD,lin3w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_xi2_gone_apT_ok (k j : nat) (U I X : BinNums.Z) : q_xi2_gone_apT k j U I X=lin3xi2_gone.apT k j U I X.
Proof. unfold q_xi2_gone_apT,lin3xi2_gone.apT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_topU_ok,?mulDq_ok,?q_w48_c_w11_tests_gD_ok,?q_w48_c_w11_tests_kL_ok). Qed.
Definition q_xi2_gone_cap64T := ltac:(let b:=eval cbv delta [lin3xi2_gone.cap64T] in lin3xi2_gone.cap64T in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xi2_gone_cap64T_ok (k j : nat) (U I X : BinNums.Z) : q_xi2_gone_cap64T k j U I X=lin3xi2_gone.cap64T k j U I X.
Proof. unfold q_xi2_gone_cap64T,lin3xi2_gone.cap64T. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_num_cap5T := ltac:(let b:=eval cbv delta [lin3xi2_num.cap5T] in lin3xi2_num.cap5T in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xi2_num_cap5T_ok (k j : nat) (U I X : BinNums.Z) : q_xi2_num_cap5T k j U I X=lin3xi2_num.cap5T k j U I X.
Proof. unfold q_xi2_num_cap5T,lin3xi2_num.cap5T. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xp7_gone_goneTwoT := ltac:(let b:=eval cbv delta [lin3xp7_gone.goneTwoT] in lin3xp7_gone.goneTwoT in let b:=eval pattern lin3xi2_gone.apT,lin3xi2_gone.cap64T,lin3xi2_num.cap5T in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_gone_apT q_xi2_gone_cap64T q_xi2_num_cap5T) in exact r end).
Lemma q_xp7_gone_goneTwoT_ok (k : nat) (H X : BinNums.Z) : q_xp7_gone_goneTwoT k H X=lin3xp7_gone.goneTwoT k H X.
Proof. unfold q_xp7_gone_goneTwoT,lin3xp7_gone.goneTwoT. cbv zeta.
 rewrite (q_xi2_gone_apT_ok k 0 H 0 X),(q_xi2_gone_cap64T_ok k 0 H 0 X),(q_xi2_num_cap5T_ok k 0 (H-1) 0 X),(q_xi2_num_cap5T_ok k 0 (H-1) 1 X). reflexivity. Qed.
Definition q_xp7_reg_highGoneT := ltac:(let b:=eval cbv delta [lin3xp7_reg.highGoneT] in lin3xp7_reg.highGoneT in let b:=eval pattern lin3xp7_gone.goneTwoT,lin3y03_level.commonT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xp7_gone_goneTwoT q_y03_level_commonT) in exact r end).
Lemma q_xp7_reg_highGoneT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xp7_reg_highGoneT n0 z r=lin3xp7_reg.highGoneT n0 z r.
Proof. unfold q_xp7_reg_highGoneT,lin3xp7_reg.highGoneT. cbv zeta. eqs ltac:(rewrite ?q_xp7_gone_goneTwoT_ok,?q_y03_level_commonT_ok). Qed.
