(* lin3xt5_reg (written by work/lin3xt5/gen.py, from genfast.py): fast copies of the checkers lin3xd8_reg.allR.
   n_MODULE_NAME = the definition of lin3MODULE.NAME with the row tests of lin3xt5_base / lin3xt5_line and the products of lin3xg8_pow; n_.._ok: it is EQUAL to the old one for all arguments.  18 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex1_branch.
From L3 Require lin3ex4_all.
From L3 Require lin3ex4_kid.
From L3 Require lin3ex4_pass.
From L3 Require lin3ex4_reg.
From L3 Require lin3ex4_wide.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_fast.
From L3 Require lin3w54_wfast.
From L3 Require lin3x54_level.
From L3 Require lin3x65_level.
From L3 Require lin3x92_level.
From L3 Require lin3xd7_reg.
From L3 Require lin3xd8_reg.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_kid.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xt5_base.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition n_y03_level_rowsT := ltac:(let b:=eval cbv delta [lin3y03_level.rowsT] in lin3y03_level.rowsT in let b:=eval pattern lin3w48_fast.levelF,lin3y03_level.paidF,lin3w48_fast.restF,lin3y03_level.oddF,lin3y03_level.lowF,lin3w54_wfast.levelEF,lin3w48_fast.cutE,lin3w48_fast.direct,lin3w48_fast.restUF in b in match b with ?G _ _ _ _ _ _ _ _ _ => let r:=eval cbv beta in (G levelN q_y03_level_paidF restN q_y03_level_oddF q_y03_level_lowF levelEN q_w48_fast_cutE q_w48_fast_direct restUN) in exact r end).
Lemma n_y03_level_rowsT_ok (k z : nat) (r : lin3y03_level.RegLevel) : n_y03_level_rowsT k z r=lin3y03_level.rowsT k z r.
Proof. unfold n_y03_level_rowsT,lin3y03_level.rowsT. cbv zeta. eqs ltac:(rewrite ?levelN_ok,?q_y03_level_paidF_ok,?restN_ok,?q_y03_level_oddF_ok,?q_y03_level_lowF_ok,?levelEN_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok,?restUN_ok). Qed.
Definition n_y03_level_commonT := ltac:(let b:=eval cbv delta [lin3y03_level.commonT] in lin3y03_level.commonT in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT n_y03_level_rowsT) in exact r end).
Lemma n_y03_level_commonT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_y03_level_commonT n0 z r=lin3y03_level.commonT n0 z r.
Proof. unfold n_y03_level_commonT,lin3y03_level.commonT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?n_y03_level_rowsT_ok). Qed.
Definition n_ex4_wide_kidW := ltac:(let b:=eval cbv delta [lin3ex4_wide.kidW] in lin3ex4_wide.kidW in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT,lin3y03_gap.liftT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_ogapT q_y03_gap_liftT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma n_ex4_wide_kidW_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_ex4_wide_kidW n0 z r=lin3ex4_wide.kidW n0 z r.
Proof. unfold n_ex4_wide_kidW,lin3ex4_wide.kidW. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_ogapT_ok,?q_y03_gap_liftT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition n_ex4_kid_kidX := ltac:(let b:=eval cbv delta [lin3ex4_kid.kidX] in lin3ex4_kid.kidX in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT,lin3y03_gap.liftT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_gapT q_y03_gap_liftT) in exact r end).
Lemma n_ex4_kid_kidX_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_ex4_kid_kidX n0 z r=lin3ex4_kid.kidX n0 z r.
Proof. unfold n_ex4_kid_kidX,lin3ex4_kid.kidX. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_gapT_ok,?q_y03_gap_liftT_ok). Qed.
Definition n_ex4_kid_kidY := ltac:(let b:=eval cbv delta [lin3ex4_kid.kidY] in lin3ex4_kid.kidY in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_gapT) in exact r end).
Lemma n_ex4_kid_kidY_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_ex4_kid_kidY n0 z r=lin3ex4_kid.kidY n0 z r.
Proof. unfold n_ex4_kid_kidY,lin3ex4_kid.kidY. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_gapT_ok). Qed.
Definition n_ex4_kid_kidO := ltac:(let b:=eval cbv delta [lin3ex4_kid.kidO] in lin3ex4_kid.kidO in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_ogapT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma n_ex4_kid_kidO_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_ex4_kid_kidO n0 z r=lin3ex4_kid.kidO n0 z r.
Proof. unfold n_ex4_kid_kidO,lin3ex4_kid.kidO. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_ogapT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition n_y03_kid_kidT := ltac:(let b:=eval cbv delta [lin3y03_kid.kidT] in lin3y03_kid.kidT in let b:=eval pattern lin3y03_level.commonT,lin3y03_kid.needT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_kid_needT) in exact r end).
Lemma n_y03_kid_kidT_ok (n0 z c : nat) (r : lin3y03_level.RegLevel) : n_y03_kid_kidT n0 z c r=lin3y03_kid.kidT n0 z c r.
Proof. unfold n_y03_kid_kidT,lin3y03_kid.kidT. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_kid_needT_ok). Qed.
Definition n_ex1_branch_switchT := ltac:(let b:=eval cbv delta [lin3ex1_branch.switchT] in lin3ex1_branch.switchT in let b:=eval pattern lin3y03_num.leT,lin3y03_num.gtT,lin3y03_num.rootT,lin3y03_level.paidF,lin3w48_fast.restF in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_gtT q_y03_num_rootT q_y03_level_paidF restN) in exact r end).
Lemma n_ex1_branch_switchT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_ex1_branch_switchT n0 z r=lin3ex1_branch.switchT n0 z r.
Proof. unfold n_ex1_branch_switchT,lin3ex1_branch.switchT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_leT_ok,?q_y03_num_gtT_ok,?q_y03_num_rootT_ok,?q_y03_level_paidF_ok,?restN_ok). Qed.
Definition n_ex4_reg_prodT := ltac:(let b:=eval cbv delta [lin3ex4_reg.prodT] in lin3ex4_reg.prodT in let b:=eval pattern lin3y03_level.commonT,lin3ex4_reg.dateK in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_ex4_reg_dateK) in exact r end).
Lemma n_ex4_reg_prodT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_ex4_reg_prodT n0 z r=lin3ex4_reg.prodT n0 z r.
Proof. unfold n_ex4_reg_prodT,lin3ex4_reg.prodT. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_ex4_reg_dateK_ok). Qed.
Definition n_x54_level_regT1 := ltac:(let b:=eval cbv delta [lin3x54_level.regT1] in lin3x54_level.regT1 in let b:=eval pattern lin3y03_level.commonT in b in match b with ?G _ => let r:=eval cbv beta in (G n_y03_level_commonT) in exact r end).
Lemma n_x54_level_regT1_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_x54_level_regT1 n0 z r=lin3x54_level.regT1 n0 z r.
Proof. unfold n_x54_level_regT1,lin3x54_level.regT1. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok). Qed.
Definition n_x65_level_regT3 := ltac:(let b:=eval cbv delta [lin3x65_level.regT3] in lin3x65_level.regT3 in let b:=eval pattern lin3y03_level.commonT in b in match b with ?G _ => let r:=eval cbv beta in (G n_y03_level_commonT) in exact r end).
Lemma n_x65_level_regT3_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_x65_level_regT3 n0 z r=lin3x65_level.regT3 n0 z r.
Proof. unfold n_x65_level_regT3,lin3x65_level.regT3. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok). Qed.
Lemma route_ext f g k r : (forall r,f r=g r) -> lin3y03_level.routeT f k r=lin3y03_level.routeT g k r.
Proof. intro H. unfold lin3y03_level.routeT,lin3y03_level.pinchT,lin3y03_level.foldT. rewrite !H. reflexivity. Qed.
Definition n_y03_level_regT (n0 z:nat) (r:lin3y03_level.RegLevel) : bool := let k:=lin3e221_loop.level (S n0) in
 if (if lin3y03_level.routeT lin3y03_level.anyT k r then n_y03_level_commonT n0 z r else false) then lin3y03_level.routeT (q_y03_level_extraT k) k r else false.
Lemma n_y03_level_regT_ok n0 z r : n_y03_level_regT n0 z r=lin3y03_level.regT n0 z r.
Proof. unfold n_y03_level_regT,lin3y03_level.regT. cbv zeta. rewrite n_y03_level_commonT_ok,(route_ext _ _ _ r (q_y03_level_extraT_ok _)). reflexivity. Qed.
Definition n_ex4_all_allT := ltac:(let b:=eval cbv delta [lin3ex4_all.allT] in lin3ex4_all.allT in let b:=eval pattern lin3ex4_kid.kidX,lin3ex4_kid.kidY,lin3ex4_kid.kidO,lin3y03_kid.kidT,lin3ex1_branch.switchT,lin3ex4_reg.prodT,lin3x54_level.regT1,lin3x65_level.regT3,lin3y03_level.regT in b in match b with ?G _ _ _ _ _ _ _ _ _ => let r:=eval cbv beta in (G n_ex4_kid_kidX n_ex4_kid_kidY n_ex4_kid_kidO n_y03_kid_kidT n_ex1_branch_switchT n_ex4_reg_prodT n_x54_level_regT1 n_x65_level_regT3 n_y03_level_regT) in exact r end).
Lemma n_ex4_all_allT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_ex4_all_allT n0 z r=lin3ex4_all.allT n0 z r.
Proof. unfold n_ex4_all_allT,lin3ex4_all.allT. cbv zeta. eqs ltac:(rewrite ?n_ex4_kid_kidX_ok,?n_ex4_kid_kidY_ok,?n_ex4_kid_kidO_ok,?n_y03_kid_kidT_ok,?n_ex1_branch_switchT_ok,?n_ex4_reg_prodT_ok,?n_x54_level_regT1_ok,?n_x65_level_regT3_ok,?n_y03_level_regT_ok). Qed.
Definition n_ex4_wide_allW := ltac:(let b:=eval cbv delta [lin3ex4_wide.allW] in lin3ex4_wide.allW in let b:=eval pattern lin3ex4_wide.kidW,lin3ex4_all.allT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_ex4_wide_kidW n_ex4_all_allT) in exact r end).
Lemma n_ex4_wide_allW_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_ex4_wide_allW n0 z r=lin3ex4_wide.allW n0 z r.
Proof. unfold n_ex4_wide_allW,lin3ex4_wide.allW. cbv zeta. eqs ltac:(rewrite ?n_ex4_wide_kidW_ok,?n_ex4_all_allT_ok). Qed.
Definition n_xd7_reg_rowL := ltac:(let b:=eval cbv delta [lin3xd7_reg.rowL] in lin3xd7_reg.rowL in let b:=eval pattern lin3y03_level.oddF,lin3w54_wfast.evenRowE,lin3w48_fast.direct,lin3w48_fast.restF in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_y03_level_oddF q_w54_wfast_evenRowE q_w48_fast_direct restN) in exact r end).
Lemma n_xd7_reg_rowL_ok (k z : nat) (r : lin3y03_level.RegLevel) : n_xd7_reg_rowL k z r=lin3xd7_reg.rowL k z r.
Proof. unfold n_xd7_reg_rowL,lin3xd7_reg.rowL. cbv zeta. eqs ltac:(rewrite ?q_y03_level_oddF_ok,?q_w54_wfast_evenRowE_ok,?q_w48_fast_direct_ok,?restN_ok). Qed.
Definition n_xd7_reg_lowLevelT := ltac:(let b:=eval cbv delta [lin3xd7_reg.lowLevelT] in lin3xd7_reg.lowLevelT in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3xd7_reg.rowL in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT n_xd7_reg_rowL) in exact r end).
Lemma n_xd7_reg_lowLevelT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xd7_reg_lowLevelT n0 z r=lin3xd7_reg.lowLevelT n0 z r.
Proof. unfold n_xd7_reg_lowLevelT,lin3xd7_reg.lowLevelT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?n_xd7_reg_rowL_ok). Qed.
Definition n_x92_level_regT5 := ltac:(let b:=eval cbv delta [lin3x92_level.regT5] in lin3x92_level.regT5 in let b:=eval pattern lin3x92_level.tollT,lin3y03_level.commonT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_x92_level_tollT n_y03_level_commonT) in exact r end).
Lemma n_x92_level_regT5_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_x92_level_regT5 n0 z r=lin3x92_level.regT5 n0 z r.
Proof. unfold n_x92_level_regT5,lin3x92_level.regT5. cbv zeta. eqs ltac:(rewrite ?q_x92_level_tollT_ok,?n_y03_level_commonT_ok). Qed.
Definition n_xd8_reg_allR := ltac:(let b:=eval cbv delta [lin3xd8_reg.allR] in lin3xd8_reg.allR in let b:=eval pattern lin3ex4_wide.allW,lin3xd7_reg.lowLevelT,lin3x92_level.regT5 in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G n_ex4_wide_allW n_xd7_reg_lowLevelT n_x92_level_regT5) in exact r end).
Lemma n_xd8_reg_allR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xd8_reg_allR n0 z r=lin3xd8_reg.allR n0 z r.
Proof. unfold n_xd8_reg_allR,lin3xd8_reg.allR. cbv zeta. eqs ltac:(rewrite ?n_ex4_wide_allW_ok,?n_xd7_reg_lowLevelT_ok,?n_x92_level_regT5_ok). Qed.
