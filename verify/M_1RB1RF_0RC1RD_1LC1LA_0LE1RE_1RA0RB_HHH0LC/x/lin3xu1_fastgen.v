(* lin3xu1_fastgen (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xu1_four.prodLevelM, lin3exv_reg.occThreeT, lin3exv_reg.zeroLevelS, lin3exv_reg.kidS.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  13 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_pass.
From L3 Require lin3exv_num.
From L3 Require lin3exv_reg.
From L3 Require lin3exv_two2.
From L3 Require lin3w48_c_w11_tests.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_c_w18_two.
From L3 Require lin3w48_fast.
From L3 Require lin3w48_pow.
From L3 Require lin3xe2_num.
From L3 Require lin3xi2_num.
From L3 Require lin3xi2_reg.
From L3 Require lin3xs4_reg.
From L3 Require lin3xu1_four.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xm2_fastgen.
From L3 Require Import lin3xs4_fast.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xu1_four_occThreeM := ltac:(let b:=eval cbv delta [lin3xu1_four.occThreeM] in lin3xu1_four.occThreeM in let b:=eval pattern lin3y03_num.rootT,lin3xs4_reg.secT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_rootT q_xs4_reg_secT) in exact r end).
Lemma q_xu1_four_occThreeM_ok (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xu1_four_occThreeM k X r C F U kd=lin3xu1_four.occThreeM k X r C F U kd.
Proof. unfold q_xu1_four_occThreeM,lin3xu1_four.occThreeM. cbv zeta. destruct kd,r;eqs ltac:(rewrite ?q_y03_num_rootT_ok,?q_xs4_reg_secT_ok). Qed.
Definition q_xu1_four_occM := ltac:(let b:=eval cbv delta [lin3xu1_four.occM] in lin3xu1_four.occM in let b:=eval pattern lin3xs4_reg.occOne,lin3xu1_four.occThreeM in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xs4_reg_occOne q_xu1_four_occThreeM) in exact r end).
Lemma q_xu1_four_occM_ok (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xu1_four_occM one k X r C F U kd=lin3xu1_four.occM one k X r C F U kd.
Proof. unfold q_xu1_four_occM,lin3xu1_four.occM. cbv zeta. eqs ltac:(rewrite ?q_xs4_reg_occOne_ok,?q_xu1_four_occThreeM_ok). Qed.
Definition q_xu1_four_headM := ltac:(let b:=eval cbv delta [lin3xu1_four.headM] in lin3xu1_four.headM in let b:=eval pattern lin3y03_num.rootT,lin3xs4_reg.secT,lin3xu1_four.occM in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_rootT q_xs4_reg_secT q_xu1_four_occM) in exact r end).
Lemma q_xu1_four_headM_ok (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xu1_four_headM one k X r C F U kd=lin3xu1_four.headM one k X r C F U kd.
Proof. unfold q_xu1_four_headM,lin3xu1_four.headM. cbv zeta. idtac;eqs ltac:(rewrite ?q_y03_num_rootT_ok,?q_xs4_reg_secT_ok,?q_xu1_four_occM_ok). Qed.
Definition q_exv_num_zeroRowS := ltac:(let b:=eval cbv delta [lin3exv_num.zeroRowS] in lin3exv_num.zeroRowS in let b:=eval pattern lin3w48_c_w11_tests.safeT,lin3w48_c_w18_two.over3T,lin3xi2_num.cap5T in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_w11_tests_safeT q_w48_c_w18_two_over3T q_xi2_num_cap5T) in exact r end).
Lemma q_exv_num_zeroRowS_ok (k : nat) (U M X : BinNums.Z) : q_exv_num_zeroRowS k U M X=lin3exv_num.zeroRowS k U M X.
Proof. unfold q_exv_num_zeroRowS,lin3exv_num.zeroRowS. cbv zeta. eqs ltac:(rewrite ?q_w48_c_w11_tests_safeT_ok,?q_w48_c_w18_two_over3T_ok,?q_xi2_num_cap5T_ok). Qed.
Definition q_xu1_four_zeroT2M := ltac:(let b:=eval cbv delta [lin3xu1_four.zeroT2M] in lin3xu1_four.zeroT2M in let b:=eval pattern lin3exv_num.zeroRowS,lin3w48_fast.restF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_exv_num_zeroRowS q_w48_fast_restF) in exact r end).
Lemma q_xu1_four_zeroT2M_ok (k z : nat) (X F U2 : BinNums.Z) (rows : list (prod BinNums.Z lin3xe2_num.rkind)) : q_xu1_four_zeroT2M k z X F U2 rows=lin3xu1_four.zeroT2M k z X F U2 rows.
Proof. unfold q_xu1_four_zeroT2M,lin3xu1_four.zeroT2M. cbv zeta. eqs ltac:(rewrite ?q_exv_num_zeroRowS_ok,?q_w48_fast_restF_ok). Qed.
Definition q_xu1_four_zeroPartM := ltac:(let b:=eval cbv delta [lin3xu1_four.zeroPartM] in lin3xu1_four.zeroPartM in let b:=eval pattern lin3y03_num.rootT,lin3xu1_four.zeroT2M in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_rootT q_xu1_four_zeroT2M) in exact r end).
Lemma q_xu1_four_zeroPartM_ok (k z : nat) (X F : BinNums.Z) (t : lin3xs4_reg.ProdLevel) : q_xu1_four_zeroPartM k z X F t=lin3xu1_four.zeroPartM k z X F t.
Proof. unfold q_xu1_four_zeroPartM,lin3xu1_four.zeroPartM. cbv zeta. eqs ltac:(rewrite ?q_y03_num_rootT_ok,?q_xu1_four_zeroT2M_ok). Qed.
Definition q_xu1_four_partsM := ltac:(let b:=eval cbv delta [lin3xu1_four.partsM] in lin3xu1_four.partsM in let b:=eval pattern lin3xu1_four.headM,lin3xs4_reg.tailT,lin3xu1_four.zeroPartM in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xu1_four_headM q_xs4_reg_tailT q_xu1_four_zeroPartM) in exact r end).
Lemma q_xu1_four_partsM_ok (n0 z : nat) (one : bool) (t : lin3xs4_reg.ProdLevel) : q_xu1_four_partsM n0 z one t=lin3xu1_four.partsM n0 z one t.
Proof. unfold q_xu1_four_partsM,lin3xu1_four.partsM. cbv zeta. destruct (snd (lin3xs4_reg.pTwo t));eqs ltac:(rewrite ?q_xu1_four_headM_ok,?q_xs4_reg_tailT_ok,?q_xu1_four_zeroPartM_ok). Qed.
Definition q_xu1_four_prodLevelM := ltac:(let b:=eval cbv delta [lin3xu1_four.prodLevelM] in lin3xu1_four.prodLevelM in let b:=eval pattern lin3xs4_reg.oneStop,lin3xs4_reg.twoStop,lin3xu1_four.partsM in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xs4_reg_oneStop q_xs4_reg_twoStop q_xu1_four_partsM) in exact r end).
Lemma q_xu1_four_prodLevelM_ok (n0 z : nat) (t : lin3xs4_reg.ProdLevel) : q_xu1_four_prodLevelM n0 z t=lin3xu1_four.prodLevelM n0 z t.
Proof. unfold q_xu1_four_prodLevelM,lin3xu1_four.prodLevelM. cbv zeta. eqs ltac:(rewrite ?q_xs4_reg_oneStop_ok,?q_xs4_reg_twoStop_ok,?q_xu1_four_partsM_ok). Qed.
Definition q_exv_reg_occThreeT := ltac:(let b:=eval cbv delta [lin3exv_reg.occThreeT] in lin3exv_reg.occThreeT in let b:=eval pattern lin3y03_level.commonT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_level_commonT) in exact r end).
Lemma q_exv_reg_occThreeT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_exv_reg_occThreeT n0 z r=lin3exv_reg.occThreeT n0 z r.
Proof. unfold q_exv_reg_occThreeT,lin3exv_reg.occThreeT. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok). Qed.
Definition q_exv_reg_rowS := ltac:(let b:=eval cbv delta [lin3exv_reg.rowS] in lin3exv_reg.rowS in let b:=eval pattern lin3exv_num.zeroRowS,lin3w48_fast.restF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_exv_num_zeroRowS q_w48_fast_restF) in exact r end).
Lemma q_exv_reg_rowS_ok (k z : nat) (r : lin3y03_level.RegLevel) : q_exv_reg_rowS k z r=lin3exv_reg.rowS k z r.
Proof. unfold q_exv_reg_rowS,lin3exv_reg.rowS. cbv zeta. eqs ltac:(rewrite ?q_exv_num_zeroRowS_ok,?q_w48_fast_restF_ok). Qed.
Definition q_exv_reg_zeroLevelS := ltac:(let b:=eval cbv delta [lin3exv_reg.zeroLevelS] in lin3exv_reg.zeroLevelS in let b:=eval pattern lin3xi2_reg.stopZ,lin3y03_num.rootT,lin3exv_reg.rowS in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_reg_stopZ q_y03_num_rootT q_exv_reg_rowS) in exact r end).
Lemma q_exv_reg_zeroLevelS_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_exv_reg_zeroLevelS n0 z r=lin3exv_reg.zeroLevelS n0 z r.
Proof. unfold q_exv_reg_zeroLevelS,lin3exv_reg.zeroLevelS. cbv zeta. eqs ltac:(rewrite ?q_xi2_reg_stopZ_ok,?q_y03_num_rootT_ok,?q_exv_reg_rowS_ok). Qed.
Definition q_exv_two2_under2T := ltac:(let b:=eval cbv delta [lin3exv_two2.under2T] in lin3exv_two2.under2T in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_exv_two2_under2T_ok (k j : nat) (U I X : BinNums.Z) : q_exv_two2_under2T k j U I X=lin3exv_two2.under2T k j U I X.
Proof. unfold q_exv_two2_under2T,lin3exv_two2.under2T. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_exv_reg_kidS := ltac:(let b:=eval cbv delta [lin3exv_reg.kidS] in lin3exv_reg.kidS in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3y03_gap.gapT,lin3exv_num.zeroRowS,lin3exv_two2.under2T,lin3w48_fast.restF in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_y03_gap_gapT q_exv_num_zeroRowS q_exv_two2_under2T q_w48_fast_restF) in exact r end).
Lemma q_exv_reg_kidS_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_exv_reg_kidS n0 z r=lin3exv_reg.kidS n0 z r.
Proof. unfold q_exv_reg_kidS,lin3exv_reg.kidS. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?q_y03_gap_gapT_ok,?q_exv_num_zeroRowS_ok,?q_exv_two2_under2T_ok,?q_w48_fast_restF_ok). Qed.
