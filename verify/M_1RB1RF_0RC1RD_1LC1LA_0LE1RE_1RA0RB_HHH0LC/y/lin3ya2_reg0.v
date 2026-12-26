From L3 Require lin3w48_fast.
From L3 Require lin3x52_kid.
From L3 Require lin3x56_kid.
From L3 Require lin3x59_level.
From L3 Require lin3x61_kid.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xt5_reg.
From L3 Require Import lin3xg8_tac.
(* lin3ya2_reg0: the fast copies of four early checkers (levels 108 to 116); no import of this file reaches a level file *)
Local Open Scope Z_scope.
Ltac eqv rw := eqs rw;repeat (match goal with |- context[match ?x with _ => _ end] => is_var x;destruct x end;eqs rw).
Definition v_x59_level_regT2 := ltac:(let b:=eval cbv delta [lin3x59_level.regT2] in lin3x59_level.regT2 in let b:=eval pattern lin3y03_level.commonT in b in match b with ?G _ => let r:=eval cbv beta in (G n_y03_level_commonT) in exact r end).
Lemma v_x59_level_regT2_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_x59_level_regT2 n0 z r=lin3x59_level.regT2 n0 z r.
Proof. unfold v_x59_level_regT2,lin3x59_level.regT2. cbv zeta. eqv ltac:(rewrite ?n_y03_level_commonT_ok). Qed.
Definition v_x61_kid_twoT := ltac:(let b:=eval cbv delta [lin3x61_kid.twoT] in lin3x61_kid.twoT in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_gapT) in exact r end).
Lemma v_x61_kid_twoT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_x61_kid_twoT n0 z r=lin3x61_kid.twoT n0 z r.
Proof. unfold v_x61_kid_twoT,lin3x61_kid.twoT. cbv zeta. eqv ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_gapT_ok). Qed.
Definition v_x56_kid_threeT := ltac:(let b:=eval cbv delta [lin3x56_kid.threeT] in lin3x56_kid.threeT in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_ogapT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma v_x56_kid_threeT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_x56_kid_threeT n0 z r=lin3x56_kid.threeT n0 z r.
Proof. unfold v_x56_kid_threeT,lin3x56_kid.threeT. cbv zeta. eqv ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_ogapT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition v_x52_kid_voidT := ltac:(let b:=eval cbv delta [lin3x52_kid.voidT] in lin3x52_kid.voidT in let b:=eval pattern lin3y03_level.commonT in b in match b with ?G _ => let r:=eval cbv beta in (G n_y03_level_commonT) in exact r end).
Lemma v_x52_kid_voidT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_x52_kid_voidT n0 z r=lin3x52_kid.voidT n0 z r.
Proof. unfold v_x52_kid_voidT,lin3x52_kid.voidT. cbv zeta. eqv ltac:(rewrite ?n_y03_level_commonT_ok). Qed.
