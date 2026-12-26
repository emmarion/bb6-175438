(* lin3xt5_regs (written by work/lin3xt5/gen.py, from genfast.py): fast copies of the checkers lin3xq3_reg.kidZ, lin3xq9_reg.foldWideR, lin3xp7_reg.highGoneT, lin3xp1_reg.oneAnyR, lin3xp0_reg.threeWideR, lin3xm8_reg.twoLeanR, lin3xn0_reg.leanF, lin3xi2_reg.zeroLevelT, lin3xk0_kid.kidL, lin3xj5_kid.kidH, lin3xh0_reg.newK, lin3xh0_reg.newR.
   n_MODULE_NAME = the definition of lin3MODULE.NAME with the row tests of lin3xt5_base / lin3xt5_line and the products of lin3xg8_pow; n_.._ok: it is EQUAL to the old one for all arguments.  36 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_kid.
From L3 Require lin3ex4_pass.
From L3 Require lin3ex4_reg.
From L3 Require lin3ex4_wide.
From L3 Require lin3w48_c_w11_tests.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_fast.
From L3 Require lin3w54_wfast.
From L3 Require lin3x92_level.
From L3 Require lin3xd7_reg.
From L3 Require lin3xd9_reg.
From L3 Require lin3xe0_reg.
From L3 Require lin3xe4_kid.
From L3 Require lin3xe4_miss.
From L3 Require lin3xe6_odd.
From L3 Require lin3xe6_reg.
From L3 Require lin3xe9_reg.
From L3 Require lin3xf1_reg.
From L3 Require lin3xf5_kid.
From L3 Require lin3xf5_reg.
From L3 Require lin3xg0_reg.
From L3 Require lin3xh0_reg.
From L3 Require lin3xh1_reg.
From L3 Require lin3xi2_face.
From L3 Require lin3xi2_num.
From L3 Require lin3xi2_reg.
From L3 Require lin3xi9_reg.
From L3 Require lin3xj5_kid.
From L3 Require lin3xk0_kid.
From L3 Require lin3xm8_reg.
From L3 Require lin3xn0_reg.
From L3 Require lin3xp0_reg.
From L3 Require lin3xp1_reg.
From L3 Require lin3xp7_gone.
From L3 Require lin3xp7_reg.
From L3 Require lin3xq3_reg.
From L3 Require lin3xq9_reg.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From L3 Require lin3y04_switch.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_high.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xh0_fastgen.
From L3 Require Import lin3xm2_fastgen.
From L3 Require Import lin3xm8_fastgen.
From L3 Require Import lin3xn0_fast.
From L3 Require Import lin3xp0_fastgen.
From L3 Require Import lin3xp1_fastgen.
From L3 Require Import lin3xp7_fastgen.
From L3 Require Import lin3xt5_base.
From L3 Require Import lin3xt5_reg.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition n_xq3_reg_kidZ := ltac:(let b:=eval cbv delta [lin3xq3_reg.kidZ] in lin3xq3_reg.kidZ in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3y03_gap.gapT,lin3xi2_num.zeroRowT,lin3w48_c_w11_tests.zeroT,lin3w48_fast.restF in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_y03_gap_gapT q_xi2_num_zeroRowT q_w48_c_w11_tests_zeroT restN) in exact r end).
Lemma n_xq3_reg_kidZ_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xq3_reg_kidZ n0 z r=lin3xq3_reg.kidZ n0 z r.
Proof. unfold n_xq3_reg_kidZ,lin3xq3_reg.kidZ. cbv zeta.
 rewrite (q_y03_num_stopT_ok (lin3e221_loop.level (S n0)) lin3y03_num.Wide (lin3y03_level.gQ r)),(q_y03_num_rootT_ok (lin3e221_loop.level (S n0)) (lin3y03_level.gR r) (lin3y03_level.gC r)),(q_y03_gap_gapT_ok (lin3e221_loop.level (S n0)) (lin3y03_level.gC r)).
 rewrite (q_xi2_num_zeroRowT_ok (lin3e221_loop.level (S n0)) (lin3y03_level.row 0 r)).
 rewrite (q_w48_c_w11_tests_zeroT_ok (lin3e221_loop.level (S n0)) 1 ((lin3y03_level.row 0 r-9)/4)).
 rewrite restN_ok. reflexivity. Qed.
Definition n_xg0_reg_rowR := ltac:(let b:=eval cbv delta [lin3xg0_reg.rowR] in lin3xg0_reg.rowR in let b:=eval pattern lin3ex4_reg.dateK,lin3y03_level.rowsT,lin3xd7_reg.rowL in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex4_reg_dateK n_y03_level_rowsT n_xd7_reg_rowL) in exact r end).
Lemma n_xg0_reg_rowR_ok (k z : nat) (r : lin3y03_level.RegLevel) : n_xg0_reg_rowR k z r=lin3xg0_reg.rowR k z r.
Proof. unfold n_xg0_reg_rowR,lin3xg0_reg.rowR. cbv zeta. eqs ltac:(rewrite ?q_ex4_reg_dateK_ok,?n_y03_level_rowsT_ok,?n_xd7_reg_rowL_ok). Qed.
Definition n_xq9_reg_foldWideR := ltac:(let b:=eval cbv delta [lin3xq9_reg.foldWideR] in lin3xq9_reg.foldWideR in let b:=eval pattern lin3xp0_reg.threeWideT,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xp0_reg_threeWideT q_y03_num_rootT n_xg0_reg_rowR) in exact r end).
Lemma n_xq9_reg_foldWideR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xq9_reg_foldWideR n0 z r=lin3xq9_reg.foldWideR n0 z r.
Proof. unfold n_xq9_reg_foldWideR,lin3xq9_reg.foldWideR. cbv zeta. eqs ltac:(rewrite ?q_xp0_reg_threeWideT_ok,?q_y03_num_rootT_ok,?n_xg0_reg_rowR_ok). Qed.
Definition n_xp7_reg_highGoneT := ltac:(let b:=eval cbv delta [lin3xp7_reg.highGoneT] in lin3xp7_reg.highGoneT in let b:=eval pattern lin3xp7_gone.goneTwoT,lin3y03_level.commonT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xp7_gone_goneTwoT n_y03_level_commonT) in exact r end).
Lemma n_xp7_reg_highGoneT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xp7_reg_highGoneT n0 z r=lin3xp7_reg.highGoneT n0 z r.
Proof. unfold n_xp7_reg_highGoneT,lin3xp7_reg.highGoneT. cbv zeta. eqs ltac:(rewrite ?q_xp7_gone_goneTwoT_ok,?n_y03_level_commonT_ok). Qed.
Definition n_xp1_reg_oneAnyR := ltac:(let b:=eval cbv delta [lin3xp1_reg.oneAnyR] in lin3xp1_reg.oneAnyR in let b:=eval pattern lin3xp1_reg.oneAnyT,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xp1_reg_oneAnyT q_y03_num_rootT n_xg0_reg_rowR) in exact r end).
Lemma n_xp1_reg_oneAnyR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xp1_reg_oneAnyR n0 z r=lin3xp1_reg.oneAnyR n0 z r.
Proof. unfold n_xp1_reg_oneAnyR,lin3xp1_reg.oneAnyR. cbv zeta. eqs ltac:(rewrite ?q_xp1_reg_oneAnyT_ok,?q_y03_num_rootT_ok,?n_xg0_reg_rowR_ok). Qed.
Definition n_xp0_reg_threeWideR := ltac:(let b:=eval cbv delta [lin3xp0_reg.threeWideR] in lin3xp0_reg.threeWideR in let b:=eval pattern lin3xp0_reg.threeWideT,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xp0_reg_threeWideT q_y03_num_rootT n_xg0_reg_rowR) in exact r end).
Lemma n_xp0_reg_threeWideR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xp0_reg_threeWideR n0 z r=lin3xp0_reg.threeWideR n0 z r.
Proof. unfold n_xp0_reg_threeWideR,lin3xp0_reg.threeWideR. cbv zeta. eqs ltac:(rewrite ?q_xp0_reg_threeWideT_ok,?q_y03_num_rootT_ok,?n_xg0_reg_rowR_ok). Qed.
Definition n_xm8_reg_twoLeanR := ltac:(let b:=eval cbv delta [lin3xm8_reg.twoLeanR] in lin3xm8_reg.twoLeanR in let b:=eval pattern lin3xm8_reg.twoLeanT,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xm8_reg_twoLeanT q_y03_num_rootT n_xg0_reg_rowR) in exact r end).
Lemma n_xm8_reg_twoLeanR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xm8_reg_twoLeanR n0 z r=lin3xm8_reg.twoLeanR n0 z r.
Proof. unfold n_xm8_reg_twoLeanR,lin3xm8_reg.twoLeanR. cbv zeta. eqs ltac:(rewrite ?q_xm8_reg_twoLeanT_ok,?q_y03_num_rootT_ok,?n_xg0_reg_rowR_ok). Qed.
Definition n_xn0_reg_leanF := ltac:(let b:=eval cbv delta [lin3xn0_reg.leanF] in lin3xn0_reg.leanF in let b:=eval pattern lin3xn0_reg.stopF,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xn0_reg_stopF q_y03_num_rootT n_xg0_reg_rowR) in exact r end).
Lemma n_xn0_reg_leanF_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xn0_reg_leanF n0 z r=lin3xn0_reg.leanF n0 z r.
Proof. unfold n_xn0_reg_leanF,lin3xn0_reg.leanF. cbv zeta. eqs ltac:(rewrite ?q_xn0_reg_stopF_ok,?q_y03_num_rootT_ok,?n_xg0_reg_rowR_ok). Qed.
Definition n_xi2_reg_rowZ := ltac:(let b:=eval cbv delta [lin3xi2_reg.rowZ] in lin3xi2_reg.rowZ in let b:=eval pattern lin3xi2_num.zeroRowT,lin3xi2_face.threeOK,lin3w48_fast.restF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_num_zeroRowT q_xi2_face_threeOK restN) in exact r end).
Lemma n_xi2_reg_rowZ_ok (k z : nat) (r : lin3y03_level.RegLevel) : n_xi2_reg_rowZ k z r=lin3xi2_reg.rowZ k z r.
Proof. unfold n_xi2_reg_rowZ,lin3xi2_reg.rowZ. cbv zeta. eqs ltac:(rewrite ?q_xi2_num_zeroRowT_ok,?q_xi2_face_threeOK_ok,?restN_ok). Qed.
Definition n_xi2_reg_zeroLevelT := ltac:(let b:=eval cbv delta [lin3xi2_reg.zeroLevelT] in lin3xi2_reg.zeroLevelT in let b:=eval pattern lin3xi2_reg.stopZ,lin3y03_num.rootT,lin3xi2_reg.rowZ in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_reg_stopZ q_y03_num_rootT n_xi2_reg_rowZ) in exact r end).
Lemma n_xi2_reg_zeroLevelT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xi2_reg_zeroLevelT n0 z r=lin3xi2_reg.zeroLevelT n0 z r.
Proof. unfold n_xi2_reg_zeroLevelT,lin3xi2_reg.zeroLevelT. cbv zeta. eqs ltac:(rewrite ?q_xi2_reg_stopZ_ok,?q_y03_num_rootT_ok,?n_xi2_reg_rowZ_ok). Qed.
Definition n_xk0_kid_kidXL := ltac:(let b:=eval cbv delta [lin3xk0_kid.kidXL] in lin3xk0_kid.kidXL in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT,lin3y03_gap.liftT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_gapT q_y03_gap_liftT) in exact r end).
Lemma n_xk0_kid_kidXL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xk0_kid_kidXL n0 z r=lin3xk0_kid.kidXL n0 z r.
Proof. unfold n_xk0_kid_kidXL,lin3xk0_kid.kidXL. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_gapT_ok,?q_y03_gap_liftT_ok). Qed.
Definition n_xk0_kid_kidYL := ltac:(let b:=eval cbv delta [lin3xk0_kid.kidYL] in lin3xk0_kid.kidYL in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_gapT) in exact r end).
Lemma n_xk0_kid_kidYL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xk0_kid_kidYL n0 z r=lin3xk0_kid.kidYL n0 z r.
Proof. unfold n_xk0_kid_kidYL,lin3xk0_kid.kidYL. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_gapT_ok). Qed.
Definition n_xk0_kid_kidOL := ltac:(let b:=eval cbv delta [lin3xk0_kid.kidOL] in lin3xk0_kid.kidOL in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_ogapT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma n_xk0_kid_kidOL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xk0_kid_kidOL n0 z r=lin3xk0_kid.kidOL n0 z r.
Proof. unfold n_xk0_kid_kidOL,lin3xk0_kid.kidOL. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_ogapT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition n_xk0_kid_kidHL := ltac:(let b:=eval cbv delta [lin3xk0_kid.kidHL] in lin3xk0_kid.kidHL in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_ogapT) in exact r end).
Lemma n_xk0_kid_kidHL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xk0_kid_kidHL n0 z r=lin3xk0_kid.kidHL n0 z r.
Proof. unfold n_xk0_kid_kidHL,lin3xk0_kid.kidHL. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_ogapT_ok). Qed.
Definition n_xk0_kid_kidL := ltac:(let b:=eval cbv delta [lin3xk0_kid.kidL] in lin3xk0_kid.kidL in let b:=eval pattern lin3xk0_kid.kidXL,lin3xk0_kid.kidYL,lin3xk0_kid.kidOL,lin3xk0_kid.kidHL in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G n_xk0_kid_kidXL n_xk0_kid_kidYL n_xk0_kid_kidOL n_xk0_kid_kidHL) in exact r end).
Lemma n_xk0_kid_kidL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xk0_kid_kidL n0 z r=lin3xk0_kid.kidL n0 z r.
Proof. unfold n_xk0_kid_kidL,lin3xk0_kid.kidL. cbv zeta. eqs ltac:(rewrite ?n_xk0_kid_kidXL_ok,?n_xk0_kid_kidYL_ok,?n_xk0_kid_kidOL_ok,?n_xk0_kid_kidHL_ok). Qed.
Definition n_xj5_kid_kidH := ltac:(let b:=eval cbv delta [lin3xj5_kid.kidH] in lin3xj5_kid.kidH in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_ogapT) in exact r end).
Lemma n_xj5_kid_kidH_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xj5_kid_kidH n0 z r=lin3xj5_kid.kidH n0 z r.
Proof. unfold n_xj5_kid_kidH,lin3xj5_kid.kidH. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_ogapT_ok). Qed.
Definition n_xe4_kid_commonM := ltac:(let b:=eval cbv delta [lin3xe4_kid.commonM] in lin3xe4_kid.commonM in let b:=eval pattern lin3y03_num.stopT,lin3xe4_miss.missT,lin3y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xe4_miss_missT n_y03_level_rowsT) in exact r end).
Lemma n_xe4_kid_commonM_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xe4_kid_commonM n0 z r=lin3xe4_kid.commonM n0 z r.
Proof. unfold n_xe4_kid_commonM,lin3xe4_kid.commonM. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_xe4_miss_missT_ok,?n_y03_level_rowsT_ok). Qed.
Definition n_xe4_kid_kidM := ltac:(let b:=eval cbv delta [lin3xe4_kid.kidM] in lin3xe4_kid.kidM in let b:=eval pattern lin3xe4_kid.commonM,lin3y03_gap.ogapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_xe4_kid_commonM q_y03_gap_ogapT) in exact r end).
Lemma n_xe4_kid_kidM_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xe4_kid_kidM n0 z r=lin3xe4_kid.kidM n0 z r.
Proof. unfold n_xe4_kid_kidM,lin3xe4_kid.kidM. cbv zeta. eqs ltac:(rewrite ?n_xe4_kid_commonM_ok,?q_y03_gap_ogapT_ok). Qed.
Definition n_xf5_kid_kidG := ltac:(let b:=eval cbv delta [lin3xf5_kid.kidG] in lin3xf5_kid.kidG in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT,lin3xf5_kid.overT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_gapT q_xf5_kid_overT) in exact r end).
Lemma n_xf5_kid_kidG_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xf5_kid_kidG n0 z r=lin3xf5_kid.kidG n0 z r.
Proof. unfold n_xf5_kid_kidG,lin3xf5_kid.kidG. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_gapT_ok,?q_xf5_kid_overT_ok). Qed.
Definition n_xf5_kid_kidGO := ltac:(let b:=eval cbv delta [lin3xf5_kid.kidGO] in lin3xf5_kid.kidGO in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT,lin3xf5_kid.overT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G n_y03_level_commonT q_y03_gap_ogapT q_xf5_kid_overT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma n_xf5_kid_kidGO_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xf5_kid_kidGO n0 z r=lin3xf5_kid.kidGO n0 z r.
Proof. unfold n_xf5_kid_kidGO,lin3xf5_kid.kidGO. cbv zeta. eqs ltac:(rewrite ?n_y03_level_commonT_ok,?q_y03_gap_ogapT_ok,?q_xf5_kid_overT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition n_xe9_reg_zeroR := ltac:(let b:=eval cbv delta [lin3xe9_reg.zeroR] in lin3xe9_reg.zeroR in let b:=eval pattern lin3x92_level.tollT,lin3y03_level.commonT,lin3ex4_reg.dateK in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_x92_level_tollT n_y03_level_commonT q_ex4_reg_dateK) in exact r end).
Lemma n_xe9_reg_zeroR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xe9_reg_zeroR n0 z r=lin3xe9_reg.zeroR n0 z r.
Proof. unfold n_xe9_reg_zeroR,lin3xe9_reg.zeroR. cbv zeta. eqs ltac:(rewrite ?q_x92_level_tollT_ok,?n_y03_level_commonT_ok,?q_ex4_reg_dateK_ok). Qed.
Definition n_xf5_kid_goneAll := ltac:(let b:=eval cbv delta [lin3xf5_kid.goneAll] in lin3xf5_kid.goneAll in let b:=eval pattern lin3xf5_kid.kidG,lin3xf5_kid.kidGO,lin3xe9_reg.zeroR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G n_xf5_kid_kidG n_xf5_kid_kidGO n_xe9_reg_zeroR) in exact r end).
Lemma n_xf5_kid_goneAll_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xf5_kid_goneAll n0 z r=lin3xf5_kid.goneAll n0 z r.
Proof. unfold n_xf5_kid_goneAll,lin3xf5_kid.goneAll. cbv zeta. eqs ltac:(rewrite ?n_xf5_kid_kidG_ok,?n_xf5_kid_kidGO_ok,?n_xe9_reg_zeroR_ok). Qed.
Definition n_xf5_reg_goneR := ltac:(let b:=eval cbv delta [lin3xf5_reg.goneR] in lin3xf5_reg.goneR in let b:=eval pattern lin3xf5_kid.overT,lin3y03_level.commonT,lin3ex4_reg.dateK in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xf5_kid_overT n_y03_level_commonT q_ex4_reg_dateK) in exact r end).
Lemma n_xf5_reg_goneR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xf5_reg_goneR n0 z r=lin3xf5_reg.goneR n0 z r.
Proof. unfold n_xf5_reg_goneR,lin3xf5_reg.goneR. cbv zeta. eqs ltac:(rewrite ?q_xf5_kid_overT_ok,?n_y03_level_commonT_ok,?q_ex4_reg_dateK_ok). Qed.
Definition n_xf5_reg_overAll := ltac:(let b:=eval cbv delta [lin3xf5_reg.overAll] in lin3xf5_reg.overAll in let b:=eval pattern lin3xf5_kid.goneAll,lin3xf5_reg.goneR in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_xf5_kid_goneAll n_xf5_reg_goneR) in exact r end).
Lemma n_xf5_reg_overAll_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xf5_reg_overAll n0 z r=lin3xf5_reg.overAll n0 z r.
Proof. unfold n_xf5_reg_overAll,lin3xf5_reg.overAll. cbv zeta. eqs ltac:(rewrite ?n_xf5_kid_goneAll_ok,?n_xf5_reg_goneR_ok). Qed.
Definition n_xh0_reg_newK := ltac:(let b:=eval cbv delta [lin3xh0_reg.newK] in lin3xh0_reg.newK in let b:=eval pattern lin3xe4_kid.kidM,lin3xf5_reg.overAll in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_xe4_kid_kidM n_xf5_reg_overAll) in exact r end).
Lemma n_xh0_reg_newK_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xh0_reg_newK n0 z r=lin3xh0_reg.newK n0 z r.
Proof. unfold n_xh0_reg_newK,lin3xh0_reg.newK. cbv zeta. eqs ltac:(rewrite ?n_xe4_kid_kidM_ok,?n_xf5_reg_overAll_ok). Qed.
Definition n_xe6_reg_rowLA := ltac:(let b:=eval cbv delta [lin3xe6_reg.rowLA] in lin3xe6_reg.rowLA in let b:=eval pattern lin3xe6_odd.oddAF,lin3w54_wfast.evenRowE,lin3w48_fast.direct,lin3w48_fast.restF in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_xe6_odd_oddAF q_w54_wfast_evenRowE q_w48_fast_direct restN) in exact r end).
Lemma n_xe6_reg_rowLA_ok (k z : nat) (r : lin3y03_level.RegLevel) : n_xe6_reg_rowLA k z r=lin3xe6_reg.rowLA k z r.
Proof. unfold n_xe6_reg_rowLA,lin3xe6_reg.rowLA. cbv zeta. eqs ltac:(rewrite ?q_xe6_odd_oddAF_ok,?q_w54_wfast_evenRowE_ok,?q_w48_fast_direct_ok,?restN_ok). Qed.
Definition n_xe6_reg_wideLowT := ltac:(let b:=eval cbv delta [lin3xe6_reg.wideLowT] in lin3xe6_reg.wideLowT in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3xe6_reg.rowLA in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT n_xe6_reg_rowLA) in exact r end).
Lemma n_xe6_reg_wideLowT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xe6_reg_wideLowT n0 z r=lin3xe6_reg.wideLowT n0 z r.
Proof. unfold n_xe6_reg_wideLowT,lin3xe6_reg.wideLowT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?n_xe6_reg_rowLA_ok). Qed.
Definition n_xd9_reg_commonM := ltac:(let b:=eval cbv delta [lin3xd9_reg.commonM] in lin3xd9_reg.commonM in let b:=eval pattern lin3xd9_reg.mergeT,lin3y03_num.rootT,lin3y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xd9_reg_mergeT q_y03_num_rootT n_y03_level_rowsT) in exact r end).
Lemma n_xd9_reg_commonM_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xd9_reg_commonM n0 z r=lin3xd9_reg.commonM n0 z r.
Proof. unfold n_xd9_reg_commonM,lin3xd9_reg.commonM. cbv zeta. eqs ltac:(rewrite ?q_xd9_reg_mergeT_ok,?q_y03_num_rootT_ok,?n_y03_level_rowsT_ok). Qed.
Definition n_xd9_reg_prodM := ltac:(let b:=eval cbv delta [lin3xd9_reg.prodM] in lin3xd9_reg.prodM in let b:=eval pattern lin3xd9_reg.commonM,lin3ex4_reg.dateK in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_xd9_reg_commonM q_ex4_reg_dateK) in exact r end).
Lemma n_xd9_reg_prodM_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xd9_reg_prodM n0 z r=lin3xd9_reg.prodM n0 z r.
Proof. unfold n_xd9_reg_prodM,lin3xd9_reg.prodM. cbv zeta. eqs ltac:(rewrite ?n_xd9_reg_commonM_ok,?q_ex4_reg_dateK_ok). Qed.
Definition n_xe0_reg_commonL := ltac:(let b:=eval cbv delta [lin3xe0_reg.commonL] in lin3xe0_reg.commonL in let b:=eval pattern lin3xe0_reg.lateT,lin3y03_num.rootT,lin3y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xe0_reg_lateT q_y03_num_rootT n_y03_level_rowsT) in exact r end).
Lemma n_xe0_reg_commonL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xe0_reg_commonL n0 z r=lin3xe0_reg.commonL n0 z r.
Proof. unfold n_xe0_reg_commonL,lin3xe0_reg.commonL. cbv zeta. eqs ltac:(rewrite ?q_xe0_reg_lateT_ok,?q_y03_num_rootT_ok,?n_y03_level_rowsT_ok). Qed.
Definition n_xe0_reg_prodL := ltac:(let b:=eval cbv delta [lin3xe0_reg.prodL] in lin3xe0_reg.prodL in let b:=eval pattern lin3xe0_reg.commonL,lin3ex4_reg.dateK in b in match b with ?G _ _ => let r:=eval cbv beta in (G n_xe0_reg_commonL q_ex4_reg_dateK) in exact r end).
Lemma n_xe0_reg_prodL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xe0_reg_prodL n0 z r=lin3xe0_reg.prodL n0 z r.
Proof. unfold n_xe0_reg_prodL,lin3xe0_reg.prodL. cbv zeta. eqs ltac:(rewrite ?n_xe0_reg_commonL_ok,?q_ex4_reg_dateK_ok). Qed.
Definition n_xf1_reg_pass2T := ltac:(let b:=eval cbv delta [lin3xf1_reg.pass2T] in lin3xf1_reg.pass2T in let b:=eval pattern lin3y03_gap.liftT,lin3y03_num.stopT,lin3y03_num.rootT,lin3xe6_reg.rowLA,lin3y03_level.commonT,lin3ex4_reg.dateK in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_gap_liftT q_y03_num_stopT q_y03_num_rootT n_xe6_reg_rowLA n_y03_level_commonT q_ex4_reg_dateK) in exact r end).
Lemma n_xf1_reg_pass2T_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xf1_reg_pass2T n0 z r=lin3xf1_reg.pass2T n0 z r.
Proof. unfold n_xf1_reg_pass2T,lin3xf1_reg.pass2T. cbv zeta. eqs ltac:(rewrite ?q_y03_gap_liftT_ok,?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?n_xe6_reg_rowLA_ok,?n_y03_level_commonT_ok,?q_ex4_reg_dateK_ok). Qed.
Definition n_xg0_reg_swT := ltac:(let b:=eval cbv delta [lin3xg0_reg.swT] in lin3xg0_reg.swT in let b:=eval pattern lin3xg0_reg.gapT4,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xg0_reg_gapT4 q_y03_num_rootT n_xg0_reg_rowR) in exact r end).
Lemma n_xg0_reg_swT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xg0_reg_swT n0 z r=lin3xg0_reg.swT n0 z r.
Proof. unfold n_xg0_reg_swT,lin3xg0_reg.swT. cbv zeta. eqs ltac:(rewrite ?q_xg0_reg_gapT4_ok,?q_y03_num_rootT_ok,?n_xg0_reg_rowR_ok). Qed.
Definition n_xi9_reg_shT := ltac:(let b:=eval cbv delta [lin3xi9_reg.shT] in lin3xi9_reg.shT in let b:=eval pattern lin3xi9_reg.shortS,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi9_reg_shortS q_y03_num_rootT n_xg0_reg_rowR) in exact r end).
Lemma n_xi9_reg_shT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xi9_reg_shT n0 z r=lin3xi9_reg.shT n0 z r.
Proof. unfold n_xi9_reg_shT,lin3xi9_reg.shT. cbv zeta. eqs ltac:(rewrite ?q_xi9_reg_shortS_ok,?q_y03_num_rootT_ok,?n_xg0_reg_rowR_ok). Qed.
Definition n_xh1_reg_highT := ltac:(let b:=eval cbv delta [lin3xh1_reg.highT] in lin3xh1_reg.highT in let b:=eval pattern lin3y03_num.stopT,lin3xh1_reg.rootW,lin3y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xh1_reg_rootW n_y03_level_rowsT) in exact r end).
Lemma n_xh1_reg_highT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xh1_reg_highT n0 z r=lin3xh1_reg.highT n0 z r.
Proof. unfold n_xh1_reg_highT,lin3xh1_reg.highT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_xh1_reg_rootW_ok,?n_y03_level_rowsT_ok). Qed.
Definition n_xh0_reg_newR := ltac:(let b:=eval cbv delta [lin3xh0_reg.newR] in lin3xh0_reg.newR in let b:=eval pattern lin3xe6_reg.wideLowT,lin3xd9_reg.prodM,lin3xe0_reg.prodL,lin3xf1_reg.pass2T,lin3xg0_reg.swT,lin3xi9_reg.shT,lin3xh1_reg.highT,lin3xf5_reg.overAll,lin3xe9_reg.zeroR in b in match b with ?G _ _ _ _ _ _ _ _ _ => let r:=eval cbv beta in (G n_xe6_reg_wideLowT n_xd9_reg_prodM n_xe0_reg_prodL n_xf1_reg_pass2T n_xg0_reg_swT n_xi9_reg_shT n_xh1_reg_highT n_xf5_reg_overAll n_xe9_reg_zeroR) in exact r end).
Lemma n_xh0_reg_newR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : n_xh0_reg_newR n0 z r=lin3xh0_reg.newR n0 z r.
Proof. unfold n_xh0_reg_newR,lin3xh0_reg.newR. cbv zeta. eqs ltac:(rewrite ?n_xe6_reg_wideLowT_ok,?n_xd9_reg_prodM_ok,?n_xe0_reg_prodL_ok,?n_xf1_reg_pass2T_ok,?n_xg0_reg_swT_ok,?n_xi9_reg_shT_ok,?n_xh1_reg_highT_ok,?n_xf5_reg_overAll_ok,?n_xe9_reg_zeroR_ok). Qed.
