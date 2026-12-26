From L3 Require lin3x64_level.
From L3 Require lin3x70_kid.
From L3 Require lin3x78_kid.
From L3 Require lin3x82_kid.
From L3 Require lin3xd8_reg.
From L3 Require lin3xe2_reg.
From L3 Require lin3xh1_reg.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xt5_reg.
From L3 Require Import lin3xt5_regs.
From L3 Require Import lin3ya2_uni.
From L3 Require Import lin3ya2_reg0.
From L3 Require Import lin3xg8_tac.
(* lin3ya2_reg (parts written by work/lin3ya2/gen.py): fast copies of the regular checkers, each EQUAL to the old one *)
Local Open Scope Z_scope.
Ltac eqv rw := eqs rw;repeat (match goal with |- context[match ?x with _ => _ end] => is_var x;destruct x end;eqs rw).
Definition v_xe2_reg_uniLevelT := ltac:(let b:=eval cbv delta [lin3xe2_reg.uniLevelT] in lin3xe2_reg.uniLevelT in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3xe2_reg.uniRowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT uniRowsN) in exact r end).
Lemma v_xe2_reg_uniLevelT_ok (n0 z : nat) (r : lin3xe2_reg.UniLevel) : v_xe2_reg_uniLevelT n0 z r=lin3xe2_reg.uniLevelT n0 z r.
Proof. unfold v_xe2_reg_uniLevelT,lin3xe2_reg.uniLevelT. cbv zeta. eqv ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?uniRowsN_ok). Qed.
Definition v_x64_level_regT4 := ltac:(let b:=eval cbv delta [lin3x64_level.regT4] in lin3x64_level.regT4 in let b:=eval pattern lin3y03_level.commonT,lin3y03_level.extraT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_level_extraT) in exact r end).
Lemma v_x64_level_regT4_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_x64_level_regT4 n0 z r=lin3x64_level.regT4 n0 z r.
Proof. unfold v_x64_level_regT4,lin3x64_level.regT4. cbv zeta. eqv ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_level_extraT_ok). Qed.
Definition v_x82_kid_twoT := ltac:(let b:=eval cbv delta [lin3x82_kid.twoT] in lin3x82_kid.twoT in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_gapT) in exact r end).
Lemma v_x82_kid_twoT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_x82_kid_twoT n0 z r=lin3x82_kid.twoT n0 z r.
Proof. unfold v_x82_kid_twoT,lin3x82_kid.twoT. cbv zeta. eqv ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_gapT_ok). Qed.
Definition v_x78_kid_oneT1 := ltac:(let b:=eval cbv delta [lin3x78_kid.oneT1] in lin3x78_kid.oneT1 in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_gapT) in exact r end).
Lemma v_x78_kid_oneT1_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_x78_kid_oneT1 n0 z r=lin3x78_kid.oneT1 n0 z r.
Proof. unfold v_x78_kid_oneT1,lin3x78_kid.oneT1. cbv zeta. eqv ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_gapT_ok). Qed.
Definition v_x70_kid_zeroT := ltac:(let b:=eval cbv delta [lin3x70_kid.zeroT] in lin3x70_kid.zeroT in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_gapT) in exact r end).
Lemma v_x70_kid_zeroT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_x70_kid_zeroT n0 z r=lin3x70_kid.zeroT n0 z r.
Proof. unfold v_x70_kid_zeroT,lin3x70_kid.zeroT. cbv zeta. eqv ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_gapT_ok). Qed.
Definition v_xh1_reg_allH := ltac:(let b:=eval cbv delta [lin3xh1_reg.allH] in lin3xh1_reg.allH in let b:=eval pattern lin3xh1_reg.highT,lin3xd8_reg.allR in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_xh1_reg_highT n_xd8_reg_allR) in exact r end).
Lemma v_xh1_reg_allH_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_xh1_reg_allH n0 z r=lin3xh1_reg.allH n0 z r.
Proof. unfold v_xh1_reg_allH,lin3xh1_reg.allH. cbv zeta. eqv ltac:(rewrite ?n_xh1_reg_highT_ok,?n_xd8_reg_allR_ok). Qed.
