(* lin3xh0_fastgen (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xh0_reg.newR, lin3xh0_reg.newK, lin3xh0_line.lineAny, lin3exe_occ.levelF.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  42 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3e27_geo.
From L3 Require lin3e83_law.
From L3 Require lin3ex4_pass.
From L3 Require lin3ex4_reg.
From L3 Require lin3ex6u_base.
From L3 Require lin3ex6u_fast.
From L3 Require lin3ex6u_level.
From L3 Require lin3exe_level.
From L3 Require lin3exe_occ.
From L3 Require lin3exe_one.
From L3 Require lin3exe_zero.
From L3 Require lin3exeb_level.
From L3 Require lin3exeb_short.
From L3 Require lin3i04_start.
From L3 Require lin3i20_start.
From L3 Require lin3w48_c_w11_tests.
From L3 Require lin3w48_c_x40_num.
From L3 Require lin3w48_c_y01g_fast.
From L3 Require lin3w48_c_y01g_num.
From L3 Require lin3w48_fast.
From L3 Require lin3w48_pow.
From L3 Require lin3xb7_cap.
From L3 Require lin3xd0_num.
From L3 Require lin3xd9_reg.
From L3 Require lin3xe0_reg.
From L3 Require lin3xe4_kid.
From L3 Require lin3xe6_reg.
From L3 Require lin3xe9_reg.
From L3 Require lin3xf1_reg.
From L3 Require lin3xf3_level.
From L3 Require lin3xf3_num.
From L3 Require lin3xf3_olevel.
From L3 Require lin3xf3_qlevel.
From L3 Require lin3xf4_level.
From L3 Require lin3xf5_kid.
From L3 Require lin3xf5_reg.
From L3 Require lin3xg0_reg.
From L3 Require lin3xg2_wide.
From L3 Require lin3xg3_level.
From L3 Require lin3xh0_line.
From L3 Require lin3xh0_reg.
From L3 Require lin3xh1_reg.
From L3 Require lin3xh4_wide.
From L3 Require lin3xi9_reg.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_high.
From L3 Require Import lin3xg8_line.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xh0_short.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xe0_reg_lateT := ltac:(let b:=eval cbv delta [lin3xe0_reg.lateT] in lin3xe0_reg.lateT in let b:=eval pattern lin3y03_num.leT,lin3y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_geT) in exact r end).
Lemma q_xe0_reg_lateT_ok (k : nat) (Q : BinNums.Z) : q_xe0_reg_lateT k Q=lin3xe0_reg.lateT k Q.
Proof. unfold q_xe0_reg_lateT,lin3xe0_reg.lateT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_leT_ok,?q_y03_num_geT_ok). Qed.
Definition q_xe0_reg_commonL := ltac:(let b:=eval cbv delta [lin3xe0_reg.commonL] in lin3xe0_reg.commonL in let b:=eval pattern lin3xe0_reg.lateT,lin3y03_num.rootT,lin3y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xe0_reg_lateT q_y03_num_rootT q_y03_level_rowsT) in exact r end).
Lemma q_xe0_reg_commonL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xe0_reg_commonL n0 z r=lin3xe0_reg.commonL n0 z r.
Proof. unfold q_xe0_reg_commonL,lin3xe0_reg.commonL. cbv zeta. eqs ltac:(rewrite ?q_xe0_reg_lateT_ok,?q_y03_num_rootT_ok,?q_y03_level_rowsT_ok). Qed.
Definition q_xe0_reg_prodL := ltac:(let b:=eval cbv delta [lin3xe0_reg.prodL] in lin3xe0_reg.prodL in let b:=eval pattern lin3xe0_reg.commonL,lin3ex4_reg.dateK in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe0_reg_commonL q_ex4_reg_dateK) in exact r end).
Lemma q_xe0_reg_prodL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xe0_reg_prodL n0 z r=lin3xe0_reg.prodL n0 z r.
Proof. unfold q_xe0_reg_prodL,lin3xe0_reg.prodL. cbv zeta. eqs ltac:(rewrite ?q_xe0_reg_commonL_ok,?q_ex4_reg_dateK_ok). Qed.
Definition q_xi9_reg_shortS := ltac:(let b:=eval cbv delta [lin3xi9_reg.shortS] in lin3xi9_reg.shortS in let b:=eval pattern lin3y03_num.leT,lin3y03_num.gtT,lin3y03_num.stopT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_gtT q_y03_num_stopT) in exact r end).
Lemma q_xi9_reg_shortS_ok (k : nat) (Q : BinNums.Z) : q_xi9_reg_shortS k Q=lin3xi9_reg.shortS k Q.
Proof. unfold q_xi9_reg_shortS,lin3xi9_reg.shortS. cbv zeta. eqs ltac:(rewrite ?q_y03_num_leT_ok,?q_y03_num_gtT_ok,?q_y03_num_stopT_ok). Qed.
Definition q_xi9_reg_shT := ltac:(let b:=eval cbv delta [lin3xi9_reg.shT] in lin3xi9_reg.shT in let b:=eval pattern lin3xi9_reg.shortS,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi9_reg_shortS q_y03_num_rootT q_xg0_reg_rowR) in exact r end).
Lemma q_xi9_reg_shT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xi9_reg_shT n0 z r=lin3xi9_reg.shT n0 z r.
Proof. unfold q_xi9_reg_shT,lin3xi9_reg.shT. cbv zeta. eqs ltac:(rewrite ?q_xi9_reg_shortS_ok,?q_y03_num_rootT_ok,?q_xg0_reg_rowR_ok). Qed.
Definition q_xh1_reg_classW := ltac:(let b:=eval cbv delta [lin3xh1_reg.classW] in lin3xh1_reg.classW in let b:=eval pattern lin3y03_num.underP,lin3y03_num.aboveP in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_underP q_y03_num_aboveP) in exact r end).
Lemma q_xh1_reg_classW_ok (k : nat) (C : BinNums.Z) : q_xh1_reg_classW k C=lin3xh1_reg.classW k C.
Proof. unfold q_xh1_reg_classW,lin3xh1_reg.classW. cbv zeta. eqs ltac:(rewrite ?q_y03_num_underP_ok,?q_y03_num_aboveP_ok). Qed.
Definition q_xh1_reg_rootW := ltac:(let b:=eval cbv delta [lin3xh1_reg.rootW] in lin3xh1_reg.rootW in let b:=eval pattern lin3y03_num.limitP,lin3y03_num.aboveP,lin3xh1_reg.classW in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_limitP q_y03_num_aboveP q_xh1_reg_classW) in exact r end).
Lemma q_xh1_reg_rootW_ok (k : nat) (C : BinNums.Z) : q_xh1_reg_rootW k C=lin3xh1_reg.rootW k C.
Proof. unfold q_xh1_reg_rootW,lin3xh1_reg.rootW. cbv zeta. eqs ltac:(rewrite ?q_y03_num_limitP_ok,?q_y03_num_aboveP_ok,?q_xh1_reg_classW_ok). Qed.
Definition q_xh1_reg_highT := ltac:(let b:=eval cbv delta [lin3xh1_reg.highT] in lin3xh1_reg.highT in let b:=eval pattern lin3y03_num.stopT,lin3xh1_reg.rootW,lin3y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xh1_reg_rootW q_y03_level_rowsT) in exact r end).
Lemma q_xh1_reg_highT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xh1_reg_highT n0 z r=lin3xh1_reg.highT n0 z r.
Proof. unfold q_xh1_reg_highT,lin3xh1_reg.highT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_xh1_reg_rootW_ok,?q_y03_level_rowsT_ok). Qed.
Definition q_xf5_reg_goneR := ltac:(let b:=eval cbv delta [lin3xf5_reg.goneR] in lin3xf5_reg.goneR in let b:=eval pattern lin3xf5_kid.overT,lin3y03_level.commonT,lin3ex4_reg.dateK in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xf5_kid_overT q_y03_level_commonT q_ex4_reg_dateK) in exact r end).
Lemma q_xf5_reg_goneR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xf5_reg_goneR n0 z r=lin3xf5_reg.goneR n0 z r.
Proof. unfold q_xf5_reg_goneR,lin3xf5_reg.goneR. cbv zeta. eqs ltac:(rewrite ?q_xf5_kid_overT_ok,?q_y03_level_commonT_ok,?q_ex4_reg_dateK_ok). Qed.
Definition q_xf5_reg_overAll := ltac:(let b:=eval cbv delta [lin3xf5_reg.overAll] in lin3xf5_reg.overAll in let b:=eval pattern lin3xf5_kid.goneAll,lin3xf5_reg.goneR in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xf5_kid_goneAll q_xf5_reg_goneR) in exact r end).
Lemma q_xf5_reg_overAll_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xf5_reg_overAll n0 z r=lin3xf5_reg.overAll n0 z r.
Proof. unfold q_xf5_reg_overAll,lin3xf5_reg.overAll. cbv zeta. eqs ltac:(rewrite ?q_xf5_kid_goneAll_ok,?q_xf5_reg_goneR_ok). Qed.
Definition q_xh0_reg_newR := ltac:(let b:=eval cbv delta [lin3xh0_reg.newR] in lin3xh0_reg.newR in let b:=eval pattern lin3xe6_reg.wideLowT,lin3xd9_reg.prodM,lin3xe0_reg.prodL,lin3xf1_reg.pass2T,lin3xg0_reg.swT,lin3xi9_reg.shT,lin3xh1_reg.highT,lin3xf5_reg.overAll,lin3xe9_reg.zeroR in b in match b with ?G _ _ _ _ _ _ _ _ _ => let r:=eval cbv beta in (G q_xe6_reg_wideLowT q_xd9_reg_prodM q_xe0_reg_prodL q_xf1_reg_pass2T q_xg0_reg_swT q_xi9_reg_shT q_xh1_reg_highT q_xf5_reg_overAll q_xe9_reg_zeroR) in exact r end).
Lemma q_xh0_reg_newR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xh0_reg_newR n0 z r=lin3xh0_reg.newR n0 z r.
Proof. unfold q_xh0_reg_newR,lin3xh0_reg.newR. cbv zeta. eqs ltac:(rewrite ?q_xe6_reg_wideLowT_ok,?q_xd9_reg_prodM_ok,?q_xe0_reg_prodL_ok,?q_xf1_reg_pass2T_ok,?q_xg0_reg_swT_ok,?q_xi9_reg_shT_ok,?q_xh1_reg_highT_ok,?q_xf5_reg_overAll_ok,?q_xe9_reg_zeroR_ok). Qed.
Definition q_xh0_reg_newK := ltac:(let b:=eval cbv delta [lin3xh0_reg.newK] in lin3xh0_reg.newK in let b:=eval pattern lin3xe4_kid.kidM,lin3xf5_reg.overAll in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe4_kid_kidM q_xf5_reg_overAll) in exact r end).
Lemma q_xh0_reg_newK_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xh0_reg_newK n0 z r=lin3xh0_reg.newK n0 z r.
Proof. unfold q_xh0_reg_newK,lin3xh0_reg.newK. cbv zeta. eqs ltac:(rewrite ?q_xe4_kid_kidM_ok,?q_xf5_reg_overAll_ok). Qed.
Definition q_exeb_level_bandT := ltac:(let b:=eval cbv delta [lin3exeb_level.bandT] in lin3exeb_level.bandT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_exeb_level_bandT_ok (k : nat) (Q : BinNums.Z) : q_exeb_level_bandT k Q=lin3exeb_level.bandT k Q.
Proof. unfold q_exeb_level_bandT,lin3exeb_level.bandT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_exeb_level_liftAllF := ltac:(let b:=eval cbv delta [lin3exeb_level.liftAllF] in lin3exeb_level.liftAllF in let b:=eval pattern lin3exeb_level.bandT,lin3ex6u_level.rootsT,lin3ex6u_fast.tableF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_exeb_level_bandT q_ex6u_level_rootsT q_ex6u_fast_tableF) in exact r end).
Lemma q_exeb_level_liftAllF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_exeb_level_liftAllF N r=lin3exeb_level.liftAllF N r.
Proof. unfold q_exeb_level_liftAllF,lin3exeb_level.liftAllF. cbv zeta. eqs ltac:(rewrite ?q_exeb_level_bandT_ok,?q_ex6u_level_rootsT_ok,?q_ex6u_fast_tableF_ok). Qed.
Definition q_exe_zero_rootsZ := ltac:(let b:=eval cbv delta [lin3exe_zero.rootsZ] in lin3exe_zero.rootsZ in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3y03_num.geT,lin3y03_num.ltT,lin3ex6u_level.rootT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_y03_num_geT q_y03_num_ltT q_ex6u_level_rootT) in exact r end).
Lemma q_exe_zero_rootsZ_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_exe_zero_rootsZ N r=lin3exe_zero.rootsZ N r.
Proof. unfold q_exe_zero_rootsZ,lin3exe_zero.rootsZ. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_y03_num_geT_ok,?q_y03_num_ltT_ok,?q_ex6u_level_rootT_ok). Qed.
Definition q_exe_zero_liftZeroF := ltac:(let b:=eval cbv delta [lin3exe_zero.liftZeroF] in lin3exe_zero.liftZeroF in let b:=eval pattern lin3ex6u_base.stopT,lin3exe_zero.rootsZ,lin3ex6u_fast.tableF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_exe_zero_rootsZ q_ex6u_fast_tableF) in exact r end).
Lemma q_exe_zero_liftZeroF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_exe_zero_liftZeroF N r=lin3exe_zero.liftZeroF N r.
Proof. unfold q_exe_zero_liftZeroF,lin3exe_zero.liftZeroF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_exe_zero_rootsZ_ok,?q_ex6u_fast_tableF_ok). Qed.
Definition q_exe_one_oneWideT := ltac:(let b:=eval cbv delta [lin3exe_one.oneWideT] in lin3exe_one.oneWideT in let b:=eval pattern lin3w48_c_y01g_num.overT in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_overT) in exact r end).
Lemma q_exe_one_oneWideT_ok (k : nat) (Q : BinNums.Z) : q_exe_one_oneWideT k Q=lin3exe_one.oneWideT k Q.
Proof. unfold q_exe_one_oneWideT,lin3exe_one.oneWideT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_exe_one_lineOneT := ltac:(let b:=eval cbv delta [lin3exe_one.lineOneT] in lin3exe_one.lineOneT in let b:=eval pattern lin3exe_one.oneWideT,lin3ex6u_level.baseF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_exe_one_oneWideT q_ex6u_level_baseF) in exact r end).
Lemma q_exe_one_lineOneT_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_exe_one_lineOneT N r=lin3exe_one.lineOneT N r.
Proof. unfold q_exe_one_lineOneT,lin3exe_one.lineOneT. cbv zeta. eqs ltac:(rewrite ?q_exe_one_oneWideT_ok,?q_ex6u_level_baseF_ok). Qed.
Definition q_xd0_num_shortT := ltac:(let b:=eval cbv delta [lin3xd0_num.shortT] in lin3xd0_num.shortT in let b:=eval pattern lin3w48_c_y01g_num.underRT,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underRT q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD) in exact r end).
Lemma q_xd0_num_shortT_ok (k : nat) (a : BinNums.Z) : q_xd0_num_shortT k a=lin3xd0_num.shortT k a.
Proof. unfold q_xd0_num_shortT,lin3xd0_num.shortT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underRT_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok). Qed.
Definition q_exeb_short_shortBase := ltac:(let b:=eval cbv delta [lin3exeb_short.shortBase] in lin3exeb_short.shortBase in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3xd0_num.shortT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_xd0_num_shortT) in exact r end).
Lemma q_exeb_short_shortBase_ok (N : nat) (r : lin3ex6u_base.LineLevel) (rows : bool) : q_exeb_short_shortBase N r rows=lin3exeb_short.shortBase N r rows.
Proof. unfold q_exeb_short_shortBase,lin3exeb_short.shortBase. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_xd0_num_shortT_ok). Qed.
Definition q_exeb_short_shortLineF := ltac:(let b:=eval cbv delta [lin3exeb_short.shortLineF] in lin3exeb_short.shortLineF in let b:=eval pattern lin3w48_c_y01g_num.fullT,lin3exeb_short.shortBase,lin3ex6u_fast.rowsF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fullT q_exeb_short_shortBase q_ex6u_fast_rowsF) in exact r end).
Lemma q_exeb_short_shortLineF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_exeb_short_shortLineF N r=lin3exeb_short.shortLineF N r.
Proof. unfold q_exeb_short_shortLineF,lin3exeb_short.shortLineF. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_fullT_ok,?q_exeb_short_shortBase_ok,?q_ex6u_fast_rowsF_ok). Qed.
Definition q_xf3_num_occ3T := ltac:(let b:=eval cbv delta [lin3xf3_num.occ3T] in lin3xf3_num.occ3T in let b:=eval pattern lin3w48_c_y01g_num.pairU,lin3w48_c_y01g_num.baseD,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_pairU q_w48_c_y01g_num_baseD q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD) in exact r end).
Lemma q_xf3_num_occ3T_ok (k : nat) (a : BinNums.Z) : q_xf3_num_occ3T k a=lin3xf3_num.occ3T k a.
Proof. unfold q_xf3_num_occ3T,lin3xf3_num.occ3T. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_pairU_ok,?q_w48_c_y01g_num_baseD_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok). Qed.
Definition q_xf3_level_rootsX := ltac:(let b:=eval cbv delta [lin3xf3_level.rootsX] in lin3xf3_level.rootsX in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3xf3_num.occ3T in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_xf3_num_occ3T) in exact r end).
Lemma q_xf3_level_rootsX_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_level_rootsX N r=lin3xf3_level.rootsX N r.
Proof. unfold q_xf3_level_rootsX,lin3xf3_level.rootsX. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_xf3_num_occ3T_ok). Qed.
Definition q_xb7_cap_capGZ := ltac:(let b:=eval cbv delta [lin3xb7_cap.capGZ] in lin3xb7_cap.capGZ in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xb7_cap_capGZ_ok (e : BinNums.Z) (k j : nat) (U I X : BinNums.Z) : q_xb7_cap_capGZ e k j U I X=lin3xb7_cap.capGZ e k j U I X.
Proof. unfold q_xb7_cap_capGZ,lin3xb7_cap.capGZ. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xf3_level_crossT := ltac:(let b:=eval cbv delta [lin3xf3_level.crossT] in lin3xf3_level.crossT in let b:=eval pattern lin3w48_c_y01g_fast.highLZ,lin3xb7_cap.capGZ,lin3w48_c_y01g_fast.zeroLZ in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_fast_highLZ q_xb7_cap_capGZ q_w48_c_y01g_fast_zeroLZ) in exact r end).
Lemma q_xf3_level_crossT_ok (ka : nat) (X u mu : BinNums.Z) : q_xf3_level_crossT ka X u mu=lin3xf3_level.crossT ka X u mu.
Proof. unfold q_xf3_level_crossT,lin3xf3_level.crossT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_fast_highLZ_ok,?q_xb7_cap_capGZ_ok,?q_w48_c_y01g_fast_zeroLZ_ok). Qed.
Definition q_xf3_level_numsXF := ltac:(let b:=eval cbv delta [lin3xf3_level.numsXF] in lin3xf3_level.numsXF in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.getE,lin3ex6u_fast.tightE,lin3ex6u_fast.cornE,lin3xf3_level.crossT,lin3ex6u_fast.cutF in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_ex6u_fast_tightE q_ex6u_fast_cornE q_xf3_level_crossT q_ex6u_fast_cutF) in exact r end).
Lemma q_xf3_level_numsXF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) : q_xf3_level_numsXF ka M c X m hx qx D=lin3xf3_level.numsXF ka M c X m hx qx D.
Proof. unfold q_xf3_level_numsXF,lin3xf3_level.numsXF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_getE_ok,?q_ex6u_fast_tightE_ok,?q_ex6u_fast_cornE_ok,?q_xf3_level_crossT_ok,?q_ex6u_fast_cutF_ok). Qed.
Definition q_xf3_level_rowsXF := ltac:(let b:=eval cbv delta [lin3xf3_level.rowsXF] in lin3xf3_level.rowsXF in let b:=eval pattern lin3xf3_level.numsXF in b in match b with ?G _ => let r:=eval cbv beta in (G q_xf3_level_numsXF) in exact r end).
Lemma q_xf3_level_rowsXF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : q_xf3_level_rowsXF ka M c X m hx qx D C Q=lin3xf3_level.rowsXF ka M c X m hx qx D C Q.
Proof. unfold q_xf3_level_rowsXF,lin3xf3_level.rowsXF. cbv zeta. eqs ltac:(rewrite ?q_xf3_level_numsXF_ok). Qed.
Definition q_xf3_level_tableXF := ltac:(let b:=eval cbv delta [lin3xf3_level.tableXF] in lin3xf3_level.tableXF in let b:=eval pattern lin3xf3_level.rowsXF in b in match b with ?G _ => let r:=eval cbv beta in (G q_xf3_level_rowsXF) in exact r end).
Lemma q_xf3_level_tableXF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_level_tableXF N r=lin3xf3_level.tableXF N r.
Proof. unfold q_xf3_level_tableXF,lin3xf3_level.tableXF. cbv zeta. eqs ltac:(rewrite ?q_xf3_level_rowsXF_ok). Qed.
Definition q_xf3_level_crossLineF := ltac:(let b:=eval cbv delta [lin3xf3_level.crossLineF] in lin3xf3_level.crossLineF in let b:=eval pattern lin3w48_c_y01g_num.twoT,lin3xf3_level.rootsX,lin3xf3_level.tableXF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_twoT q_xf3_level_rootsX q_xf3_level_tableXF) in exact r end).
Lemma q_xf3_level_crossLineF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_level_crossLineF N r=lin3xf3_level.crossLineF N r.
Proof. unfold q_xf3_level_crossLineF,lin3xf3_level.crossLineF. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_twoT_ok,?q_xf3_level_rootsX_ok,?q_xf3_level_tableXF_ok). Qed.
Definition q_w48_c_x40_num_occT := ltac:(let b:=eval cbv delta [lin3w48_c_x40_num.occT] in lin3w48_c_x40_num.occT in let b:=eval pattern lin3w48_c_y01g_num.pairU,lin3w48_c_y01g_num.baseD,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_pairU q_w48_c_y01g_num_baseD q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD) in exact r end).
Lemma q_w48_c_x40_num_occT_ok (k : nat) (a : BinNums.Z) : q_w48_c_x40_num_occT k a=lin3w48_c_x40_num.occT k a.
Proof. unfold q_w48_c_x40_num_occT,lin3w48_c_x40_num.occT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_pairU_ok,?q_w48_c_y01g_num_baseD_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok). Qed.
Definition q_xf3_olevel_rootsO := ltac:(let b:=eval cbv delta [lin3xf3_olevel.rootsO] in lin3xf3_olevel.rootsO in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3w48_c_x40_num.occT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_w48_c_x40_num_occT) in exact r end).
Lemma q_xf3_olevel_rootsO_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_olevel_rootsO N r=lin3xf3_olevel.rootsO N r.
Proof. unfold q_xf3_olevel_rootsO,lin3xf3_olevel.rootsO. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_w48_c_x40_num_occT_ok). Qed.
Definition q_xf3_olevel_extraO := ltac:(let b:=eval cbv delta [lin3xf3_olevel.extraO] in lin3xf3_olevel.extraO in let b:=eval pattern lin3w48_c_y01g_fast.zeroLZ in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_c_y01g_fast_zeroLZ) in exact r end).
Lemma q_xf3_olevel_extraO_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_olevel_extraO N r=lin3xf3_olevel.extraO N r.
Proof. unfold q_xf3_olevel_extraO,lin3xf3_olevel.extraO. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_fast_zeroLZ_ok). Qed.
Definition q_xf3_olevel_headO := ltac:(let b:=eval cbv delta [lin3xf3_olevel.headO] in lin3xf3_olevel.headO in let b:=eval pattern lin3xf3_olevel.rootsO,lin3xf3_olevel.extraO in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xf3_olevel_rootsO q_xf3_olevel_extraO) in exact r end).
Lemma q_xf3_olevel_headO_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_olevel_headO N r=lin3xf3_olevel.headO N r.
Proof. unfold q_xf3_olevel_headO,lin3xf3_olevel.headO. cbv zeta. eqs ltac:(rewrite ?q_xf3_olevel_rootsO_ok,?q_xf3_olevel_extraO_ok). Qed.
Definition q_xf3_olevel_tableOF := ltac:(let b:=eval cbv delta [lin3xf3_olevel.tableOF] in lin3xf3_olevel.tableOF in let b:=eval pattern lin3ex6u_fast.rowsF in b in match b with ?G _ => let r:=eval cbv beta in (G q_ex6u_fast_rowsF) in exact r end).
Lemma q_xf3_olevel_tableOF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_olevel_tableOF N r=lin3xf3_olevel.tableOF N r.
Proof. unfold q_xf3_olevel_tableOF,lin3xf3_olevel.tableOF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_fast_rowsF_ok). Qed.
Definition q_xf3_olevel_lowLineF := ltac:(let b:=eval cbv delta [lin3xf3_olevel.lowLineF] in lin3xf3_olevel.lowLineF in let b:=eval pattern lin3ex6u_base.stopT,lin3xf3_olevel.headO,lin3xf3_olevel.tableOF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_xf3_olevel_headO q_xf3_olevel_tableOF) in exact r end).
Lemma q_xf3_olevel_lowLineF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_olevel_lowLineF N r=lin3xf3_olevel.lowLineF N r.
Proof. unfold q_xf3_olevel_lowLineF,lin3xf3_olevel.lowLineF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_xf3_olevel_headO_ok,?q_xf3_olevel_tableOF_ok). Qed.
Definition q_xf3_qlevel_rootsO := ltac:(let b:=eval cbv delta [lin3xf3_qlevel.rootsO] in lin3xf3_qlevel.rootsO in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3w48_c_x40_num.occT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_w48_c_x40_num_occT) in exact r end).
Lemma q_xf3_qlevel_rootsO_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_qlevel_rootsO N r=lin3xf3_qlevel.rootsO N r.
Proof. unfold q_xf3_qlevel_rootsO,lin3xf3_qlevel.rootsO. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_w48_c_x40_num_occT_ok). Qed.
Definition q_xf3_qlevel_headO := ltac:(let b:=eval cbv delta [lin3xf3_qlevel.headO] in lin3xf3_qlevel.headO in let b:=eval pattern lin3xf3_qlevel.rootsO in b in match b with ?G _ => let r:=eval cbv beta in (G q_xf3_qlevel_rootsO) in exact r end).
Lemma q_xf3_qlevel_headO_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_qlevel_headO N r=lin3xf3_qlevel.headO N r.
Proof. unfold q_xf3_qlevel_headO,lin3xf3_qlevel.headO. cbv zeta. eqs ltac:(rewrite ?q_xf3_qlevel_rootsO_ok). Qed.
Definition q_xf3_qlevel_tableOF := ltac:(let b:=eval cbv delta [lin3xf3_qlevel.tableOF] in lin3xf3_qlevel.tableOF in let b:=eval pattern lin3ex6u_fast.rowsF in b in match b with ?G _ => let r:=eval cbv beta in (G q_ex6u_fast_rowsF) in exact r end).
Lemma q_xf3_qlevel_tableOF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_qlevel_tableOF N r=lin3xf3_qlevel.tableOF N r.
Proof. unfold q_xf3_qlevel_tableOF,lin3xf3_qlevel.tableOF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_fast_rowsF_ok). Qed.
Definition q_xf3_qlevel_lowOneF := ltac:(let b:=eval cbv delta [lin3xf3_qlevel.lowOneF] in lin3xf3_qlevel.lowOneF in let b:=eval pattern lin3ex6u_base.stopT,lin3xf3_qlevel.headO,lin3xf3_qlevel.tableOF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_xf3_qlevel_headO q_xf3_qlevel_tableOF) in exact r end).
Lemma q_xf3_qlevel_lowOneF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf3_qlevel_lowOneF N r=lin3xf3_qlevel.lowOneF N r.
Proof. unfold q_xf3_qlevel_lowOneF,lin3xf3_qlevel.lowOneF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_xf3_qlevel_headO_ok,?q_xf3_qlevel_tableOF_ok). Qed.
Definition q_xh0_line_lineAny := ltac:(let b:=eval cbv delta [lin3xh0_line.lineAny] in lin3xh0_line.lineAny in let b:=eval pattern lin3exeb_level.liftAllF,lin3exe_zero.liftZeroF,lin3exe_one.lineOneT,lin3exeb_short.shortLineF,lin3xf3_level.crossLineF,lin3xf3_olevel.lowLineF,lin3xf3_qlevel.lowOneF,lin3xf4_level.lineLowF,lin3xh4_wide.shortLineF,lin3xg3_level.lineSF,lin3xg2_wide.lineWideF in b in match b with ?G _ _ _ _ _ _ _ _ _ _ _ => let r:=eval cbv beta in (G q_exeb_level_liftAllF q_exe_zero_liftZeroF q_exe_one_lineOneT q_exeb_short_shortLineF q_xf3_level_crossLineF q_xf3_olevel_lowLineF q_xf3_qlevel_lowOneF q_xf4_level_lineLowF shortLineq q_xg3_level_lineSF q_xg2_wide_lineWideF) in exact r end).
Lemma q_xh0_line_lineAny_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xh0_line_lineAny N r=lin3xh0_line.lineAny N r.
Proof. unfold q_xh0_line_lineAny,lin3xh0_line.lineAny. cbv zeta. eqs ltac:(rewrite ?q_exeb_level_liftAllF_ok,?q_exe_zero_liftZeroF_ok,?q_exe_one_lineOneT_ok,?q_exeb_short_shortLineF_ok,?q_xf3_level_crossLineF_ok,?q_xf3_olevel_lowLineF_ok,?q_xf3_qlevel_lowOneF_ok,?q_xf4_level_lineLowF_ok,?shortLineq_ok,?q_xg3_level_lineSF_ok,?q_xg2_wide_lineWideF_ok). Qed.
Definition q_exe_occ_rootO := ltac:(let b:=eval cbv delta [lin3exe_occ.rootO] in lin3exe_occ.rootO in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3w48_c_x40_num.occT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_w48_c_x40_num_occT) in exact r end).
Lemma q_exe_occ_rootO_ok (N : nat) (r : lin3exe_occ.OccLevel) : q_exe_occ_rootO N r=lin3exe_occ.rootO N r.
Proof. unfold q_exe_occ_rootO,lin3exe_occ.rootO. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_w48_c_x40_num_occT_ok). Qed.
Definition q_exe_occ_levelF := ltac:(let b:=eval cbv delta [lin3exe_occ.levelF] in lin3exe_occ.levelF in let b:=eval pattern lin3w48_c_y01g_num.fourT,lin3exe_occ.rootO,lin3ex6u_fast.rowsF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fourT q_exe_occ_rootO q_ex6u_fast_rowsF) in exact r end).
Lemma q_exe_occ_levelF_ok (N : nat) (r : lin3exe_occ.OccLevel) : q_exe_occ_levelF N r=lin3exe_occ.levelF N r.
Proof. unfold q_exe_occ_levelF,lin3exe_occ.levelF. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_fourT_ok,?q_exe_occ_rootO_ok,?q_ex6u_fast_rowsF_ok). Qed.
