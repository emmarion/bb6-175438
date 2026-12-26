From L3 Require lin3ex6u_base.
From L3 Require lin3ex6u_level.
From L3 Require lin3exe_level.
From L3 Require lin3exe_occ.
From L3 Require lin3exeb_level.
From L3 Require lin3w48_c_y01g_num.
From L3 Require lin3w48_c_y01h_level.
From L3 Require lin3w48_linefast.
From L3 Require lin3x43_level.
From L3 Require lin3x91_level.
From L3 Require lin3xb7_level.
From L3 Require lin3xb7_num.
From L3 Require lin3xd0_level.
From L3 Require lin3xd0_num.
From L3 Require lin3xd3_level.
From L3 Require lin3xe1_wire.
From L3 Require lin3xe5_level.
From L3 Require lin3xe5_num.
From L3 Require lin3xf3_olevel.
From L3 Require lin3xf3_qlevel.
From L3 Require lin3xf4_level.
From L3 Require lin3xf4_num.
From L3 Require lin3xg3_level.
From L3 Require lin3xg3_num.
From L3 Require lin3xi3_level.
From L3 Require lin3xk6_level.
From L3 Require lin3xk6_num.
From L3 Require lin3ya2_line.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_line.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xh0_fastgen.
From L3 Require Import lin3xm2_fastgen.
From L3 Require Import lin3xt5_line.
From L3 Require Import lin3ya2_line.
From L3 Require Import lin3ya2_line0.
From L3 Require Import lin3ya2_lin0.
From L3 Require Import lin3xg8_tac.
(* lin3ya2_lin (parts written by work/lin3ya2/gen.py): fast copies of the line checkers, each EQUAL to the old one *)
Local Open Scope Z_scope.
Ltac eqv rw := eqs rw;repeat (match goal with |- context[match ?x with _ => _ end] => is_var x;destruct x end;eqs rw).
Definition v_x91_level_rootsT := ltac:(let b:=eval cbv delta [lin3x91_level.rootsT] in lin3x91_level.rootsT in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3x91_level.rootT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 v_x91_level_rootT) in exact r end).
Lemma v_x91_level_rootsT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_x91_level_rootsT N r=lin3x91_level.rootsT N r.
Proof. unfold v_x91_level_rootsT,lin3x91_level.rootsT. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?v_x91_level_rootT_ok). Qed.
Definition v_x91_level_baseT := ltac:(let b:=eval cbv delta [lin3x91_level.baseT] in lin3x91_level.baseT in let b:=eval pattern lin3x91_level.rootsT,lin3w48_c_y01h_level.tableT in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_x91_level_rootsT v_w48_c_y01h_level_tableT) in exact r end).
Lemma v_x91_level_baseT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_x91_level_baseT N r=lin3x91_level.baseT N r.
Proof. unfold v_x91_level_baseT,lin3x91_level.baseT. cbv zeta. eqv ltac:(rewrite ?v_x91_level_rootsT_ok,?v_w48_c_y01h_level_tableT_ok). Qed.
Definition v_x91_level_lineT := ltac:(let b:=eval cbv delta [lin3x91_level.lineT] in lin3x91_level.lineT in let b:=eval pattern lin3w48_c_y01h_level.stopT,lin3x91_level.baseT in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_w48_c_y01h_level_stopT v_x91_level_baseT) in exact r end).
Lemma v_x91_level_lineT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_x91_level_lineT N r=lin3x91_level.lineT N r.
Proof. unfold v_x91_level_lineT,lin3x91_level.lineT. cbv zeta. eqv ltac:(rewrite ?v_w48_c_y01h_level_stopT_ok,?v_x91_level_baseT_ok). Qed.
Definition v_ex6u_level_baseT := ltac:(let b:=eval cbv delta [lin3ex6u_level.baseT] in lin3ex6u_level.baseT in let b:=eval pattern lin3ex6u_level.rootsT,lin3ex6u_base.tableT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_level_rootsT v_ex6u_base_tableT) in exact r end).
Lemma v_ex6u_level_baseT_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_ex6u_level_baseT N r=lin3ex6u_level.baseT N r.
Proof. unfold v_ex6u_level_baseT,lin3ex6u_level.baseT. cbv zeta. eqv ltac:(rewrite ?q_ex6u_level_rootsT_ok,?v_ex6u_base_tableT_ok). Qed.
Definition v_ex6u_level_lineT := ltac:(let b:=eval cbv delta [lin3ex6u_level.lineT] in lin3ex6u_level.lineT in let b:=eval pattern lin3ex6u_base.stopT,lin3ex6u_level.baseT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT v_ex6u_level_baseT) in exact r end).
Lemma v_ex6u_level_lineT_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_ex6u_level_lineT N r=lin3ex6u_level.lineT N r.
Proof. unfold v_ex6u_level_lineT,lin3ex6u_level.lineT. cbv zeta. eqv ltac:(rewrite ?q_ex6u_base_stopT_ok,?v_ex6u_level_baseT_ok). Qed.
Definition v_xd3_level_liftAll := ltac:(let b:=eval cbv delta [lin3xd3_level.liftAll] in lin3xd3_level.liftAll in let b:=eval pattern lin3xd3_level.bandT,lin3x43_level.liftBase in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xd3_level_bandT v_x43_level_liftBase) in exact r end).
Lemma v_xd3_level_liftAll_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_xd3_level_liftAll N r=lin3xd3_level.liftAll N r.
Proof. unfold v_xd3_level_liftAll,lin3xd3_level.liftAll. cbv zeta. eqv ltac:(rewrite ?q_xd3_level_bandT_ok,?v_x43_level_liftBase_ok). Qed.
Definition v_exeb_level_liftAll := ltac:(let b:=eval cbv delta [lin3exeb_level.liftAll] in lin3exeb_level.liftAll in let b:=eval pattern lin3exeb_level.bandT,lin3exe_level.liftBase in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_exeb_level_bandT v_exe_level_liftBase) in exact r end).
Lemma v_exeb_level_liftAll_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_exeb_level_liftAll N r=lin3exeb_level.liftAll N r.
Proof. unfold v_exeb_level_liftAll,lin3exeb_level.liftAll. cbv zeta. eqv ltac:(rewrite ?q_exeb_level_bandT_ok,?v_exe_level_liftBase_ok). Qed.
Definition v_xe1_wire_fourPassT := ltac:(let b:=eval cbv delta [lin3xe1_wire.fourPassT] in lin3xe1_wire.fourPassT in let b:=eval pattern lin3w48_c_y01g_num.fourT,lin3ex6u_level.baseT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fourT v_ex6u_level_baseT) in exact r end).
Lemma v_xe1_wire_fourPassT_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xe1_wire_fourPassT N r=lin3xe1_wire.fourPassT N r.
Proof. unfold v_xe1_wire_fourPassT,lin3xe1_wire.fourPassT. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_fourT_ok,?v_ex6u_level_baseT_ok). Qed.
Definition v_xe1_wire_lineX := ltac:(let b:=eval cbv delta [lin3xe1_wire.lineX] in lin3xe1_wire.lineX in let b:=eval pattern lin3ex6u_level.lineT,lin3xe1_wire.fourPassT in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_ex6u_level_lineT v_xe1_wire_fourPassT) in exact r end).
Lemma v_xe1_wire_lineX_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xe1_wire_lineX N r=lin3xe1_wire.lineX N r.
Proof. unfold v_xe1_wire_lineX,lin3xe1_wire.lineX. cbv zeta. eqv ltac:(rewrite ?v_ex6u_level_lineT_ok,?v_xe1_wire_fourPassT_ok). Qed.
Definition v_xe5_num_rowsT1 := ltac:(let b:=eval cbv delta [lin3xe5_num.rowsT1] in lin3xe5_num.rowsT1 in let b:=eval pattern lin3xe5_num.numsT1 in b in match b with ?G _ => let r:=eval cbv beta in (G numsN1) in exact r end).
Lemma v_xe5_num_rowsT1_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : v_xe5_num_rowsT1 ka M c X m hx qx D C Q=lin3xe5_num.rowsT1 ka M c X m hx qx D C Q.
Proof. unfold v_xe5_num_rowsT1,lin3xe5_num.rowsT1. cbv zeta. eqv ltac:(rewrite ?lin3ya2_line0.numsN1_s). Qed.
Definition v_xe5_level_tableT1 := ltac:(let b:=eval cbv delta [lin3xe5_level.tableT1] in lin3xe5_level.tableT1 in let b:=eval pattern lin3xe5_num.rowsT1 in b in match b with ?G _ => let r:=eval cbv beta in (G v_xe5_num_rowsT1) in exact r end).
Lemma v_xe5_level_tableT1_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xe5_level_tableT1 N r=lin3xe5_level.tableT1 N r.
Proof. unfold v_xe5_level_tableT1,lin3xe5_level.tableT1. cbv zeta. eqv ltac:(rewrite ?v_xe5_num_rowsT1_ok). Qed.
Definition v_xe5_level_baseT32 := ltac:(let b:=eval cbv delta [lin3xe5_level.baseT32] in lin3xe5_level.baseT32 in let b:=eval pattern lin3xe5_level.rootsT32,lin3xe5_level.tableT1 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_level_rootsT32 v_xe5_level_tableT1) in exact r end).
Lemma v_xe5_level_baseT32_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xe5_level_baseT32 N r=lin3xe5_level.baseT32 N r.
Proof. unfold v_xe5_level_baseT32,lin3xe5_level.baseT32. cbv zeta. eqv ltac:(rewrite ?q_xe5_level_rootsT32_ok,?v_xe5_level_tableT1_ok). Qed.
Definition v_xe5_level_lineT32 := ltac:(let b:=eval cbv delta [lin3xe5_level.lineT32] in lin3xe5_level.lineT32 in let b:=eval pattern lin3ex6u_base.stopT,lin3xe5_level.baseT32 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT v_xe5_level_baseT32) in exact r end).
Lemma v_xe5_level_lineT32_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xe5_level_lineT32 N r=lin3xe5_level.lineT32 N r.
Proof. unfold v_xe5_level_lineT32,lin3xe5_level.lineT32. cbv zeta. eqv ltac:(rewrite ?q_ex6u_base_stopT_ok,?v_xe5_level_baseT32_ok). Qed.
Definition v_xe5_level_fourPassT32 := ltac:(let b:=eval cbv delta [lin3xe5_level.fourPassT32] in lin3xe5_level.fourPassT32 in let b:=eval pattern lin3w48_c_y01g_num.fourT,lin3xe5_level.baseT32 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fourT v_xe5_level_baseT32) in exact r end).
Lemma v_xe5_level_fourPassT32_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xe5_level_fourPassT32 N r=lin3xe5_level.fourPassT32 N r.
Proof. unfold v_xe5_level_fourPassT32,lin3xe5_level.fourPassT32. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_fourT_ok,?v_xe5_level_baseT32_ok). Qed.
Definition v_xe5_level_lineY := ltac:(let b:=eval cbv delta [lin3xe5_level.lineY] in lin3xe5_level.lineY in let b:=eval pattern lin3xe5_level.lineT32,lin3xe5_level.fourPassT32 in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_xe5_level_lineT32 v_xe5_level_fourPassT32) in exact r end).
Lemma v_xe5_level_lineY_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xe5_level_lineY N r=lin3xe5_level.lineY N r.
Proof. unfold v_xe5_level_lineY,lin3xe5_level.lineY. cbv zeta. eqv ltac:(rewrite ?v_xe5_level_lineT32_ok,?v_xe5_level_fourPassT32_ok). Qed.
Definition v_xf4_num_rowsTU := ltac:(let b:=eval cbv delta [lin3xf4_num.rowsTU] in lin3xf4_num.rowsTU in let b:=eval pattern lin3xf4_num.numsTU in b in match b with ?G _ => let r:=eval cbv beta in (G numsUN) in exact r end).
Lemma v_xf4_num_rowsTU_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : v_xf4_num_rowsTU ka M c X m hx qx D C Q=lin3xf4_num.rowsTU ka M c X m hx qx D C Q.
Proof. unfold v_xf4_num_rowsTU,lin3xf4_num.rowsTU. cbv zeta. eqv ltac:(rewrite ?lin3ya2_line0.numsUN_s). Qed.
Definition v_xf4_level_tableTU := ltac:(let b:=eval cbv delta [lin3xf4_level.tableTU] in lin3xf4_level.tableTU in let b:=eval pattern lin3xf4_num.rowsTU in b in match b with ?G _ => let r:=eval cbv beta in (G v_xf4_num_rowsTU) in exact r end).
Lemma v_xf4_level_tableTU_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf4_level_tableTU N r=lin3xf4_level.tableTU N r.
Proof. unfold v_xf4_level_tableTU,lin3xf4_level.tableTU. cbv zeta. eqv ltac:(rewrite ?v_xf4_num_rowsTU_ok). Qed.
Definition v_xf4_level_baseTU := ltac:(let b:=eval cbv delta [lin3xf4_level.baseTU] in lin3xf4_level.baseTU in let b:=eval pattern lin3xe5_level.rootsT32,lin3xf4_level.tableTU in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_level_rootsT32 v_xf4_level_tableTU) in exact r end).
Lemma v_xf4_level_baseTU_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf4_level_baseTU N r=lin3xf4_level.baseTU N r.
Proof. unfold v_xf4_level_baseTU,lin3xf4_level.baseTU. cbv zeta. eqv ltac:(rewrite ?q_xe5_level_rootsT32_ok,?v_xf4_level_tableTU_ok). Qed.
Definition v_xf4_level_lineLow := ltac:(let b:=eval cbv delta [lin3xf4_level.lineLow] in lin3xf4_level.lineLow in let b:=eval pattern lin3w48_c_y01g_num.fourT,lin3xf4_level.baseTU in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fourT v_xf4_level_baseTU) in exact r end).
Lemma v_xf4_level_lineLow_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf4_level_lineLow N r=lin3xf4_level.lineLow N r.
Proof. unfold v_xf4_level_lineLow,lin3xf4_level.lineLow. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_fourT_ok,?v_xf4_level_baseTU_ok). Qed.
Definition v_xf3_olevel_tableO := ltac:(let b:=eval cbv delta [lin3xf3_olevel.tableO] in lin3xf3_olevel.tableO in let b:=eval pattern lin3ex6u_base.rowsT in b in match b with ?G _ => let r:=eval cbv beta in (G v_ex6u_base_rowsT) in exact r end).
Lemma v_xf3_olevel_tableO_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf3_olevel_tableO N r=lin3xf3_olevel.tableO N r.
Proof. unfold v_xf3_olevel_tableO,lin3xf3_olevel.tableO. cbv zeta. eqv ltac:(rewrite ?v_ex6u_base_rowsT_ok). Qed.
Definition v_xf3_olevel_baseO := ltac:(let b:=eval cbv delta [lin3xf3_olevel.baseO] in lin3xf3_olevel.baseO in let b:=eval pattern lin3xf3_olevel.headO,lin3xf3_olevel.tableO in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xf3_olevel_headO v_xf3_olevel_tableO) in exact r end).
Lemma v_xf3_olevel_baseO_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf3_olevel_baseO N r=lin3xf3_olevel.baseO N r.
Proof. unfold v_xf3_olevel_baseO,lin3xf3_olevel.baseO. cbv zeta. eqv ltac:(rewrite ?q_xf3_olevel_headO_ok,?v_xf3_olevel_tableO_ok). Qed.
Definition v_xf3_olevel_lowLine := ltac:(let b:=eval cbv delta [lin3xf3_olevel.lowLine] in lin3xf3_olevel.lowLine in let b:=eval pattern lin3ex6u_base.stopT,lin3xf3_olevel.baseO in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT v_xf3_olevel_baseO) in exact r end).
Lemma v_xf3_olevel_lowLine_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf3_olevel_lowLine N r=lin3xf3_olevel.lowLine N r.
Proof. unfold v_xf3_olevel_lowLine,lin3xf3_olevel.lowLine. cbv zeta. eqv ltac:(rewrite ?q_ex6u_base_stopT_ok,?v_xf3_olevel_baseO_ok). Qed.
Definition v_xf3_qlevel_tableO := ltac:(let b:=eval cbv delta [lin3xf3_qlevel.tableO] in lin3xf3_qlevel.tableO in let b:=eval pattern lin3ex6u_base.rowsT in b in match b with ?G _ => let r:=eval cbv beta in (G v_ex6u_base_rowsT) in exact r end).
Lemma v_xf3_qlevel_tableO_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf3_qlevel_tableO N r=lin3xf3_qlevel.tableO N r.
Proof. unfold v_xf3_qlevel_tableO,lin3xf3_qlevel.tableO. cbv zeta. eqv ltac:(rewrite ?v_ex6u_base_rowsT_ok). Qed.
Definition v_xf3_qlevel_baseO := ltac:(let b:=eval cbv delta [lin3xf3_qlevel.baseO] in lin3xf3_qlevel.baseO in let b:=eval pattern lin3xf3_qlevel.headO,lin3xf3_qlevel.tableO in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xf3_qlevel_headO v_xf3_qlevel_tableO) in exact r end).
Lemma v_xf3_qlevel_baseO_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf3_qlevel_baseO N r=lin3xf3_qlevel.baseO N r.
Proof. unfold v_xf3_qlevel_baseO,lin3xf3_qlevel.baseO. cbv zeta. eqv ltac:(rewrite ?q_xf3_qlevel_headO_ok,?v_xf3_qlevel_tableO_ok). Qed.
Definition v_xf3_qlevel_lowOne := ltac:(let b:=eval cbv delta [lin3xf3_qlevel.lowOne] in lin3xf3_qlevel.lowOne in let b:=eval pattern lin3ex6u_base.stopT,lin3xf3_qlevel.baseO in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT v_xf3_qlevel_baseO) in exact r end).
Lemma v_xf3_qlevel_lowOne_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf3_qlevel_lowOne N r=lin3xf3_qlevel.lowOne N r.
Proof. unfold v_xf3_qlevel_lowOne,lin3xf3_qlevel.lowOne. cbv zeta. eqv ltac:(rewrite ?q_ex6u_base_stopT_ok,?v_xf3_qlevel_baseO_ok). Qed.
Definition v_xb7_num_occ3T := ltac:(let b:=eval cbv delta [lin3xb7_num.occ3T] in lin3xb7_num.occ3T in let b:=eval pattern lin3w48_c_y01g_num.pairU,lin3w48_c_y01g_num.baseD,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_pairU q_w48_c_y01g_num_baseD q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD) in exact r end).
Lemma v_xb7_num_occ3T_ok (k : nat) (a : BinNums.Z) : v_xb7_num_occ3T k a=lin3xb7_num.occ3T k a.
Proof. unfold v_xb7_num_occ3T,lin3xb7_num.occ3T. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_pairU_ok,?q_w48_c_y01g_num_baseD_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok). Qed.
Definition v_xb7_level_rootsX := ltac:(let b:=eval cbv delta [lin3xb7_level.rootsX] in lin3xb7_level.rootsX in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3xb7_num.occ3T in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 v_xb7_num_occ3T) in exact r end).
Lemma v_xb7_level_rootsX_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_xb7_level_rootsX N r=lin3xb7_level.rootsX N r.
Proof. unfold v_xb7_level_rootsX,lin3xb7_level.rootsX. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?v_xb7_num_occ3T_ok). Qed.
Definition v_xb7_level_rowsX := ltac:(let b:=eval cbv delta [lin3xb7_level.rowsX] in lin3xb7_level.rowsX in let b:=eval pattern lin3xb7_level.numsX in b in match b with ?G _ => let r:=eval cbv beta in (G numsXN) in exact r end).
Lemma v_xb7_level_rowsX_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : v_xb7_level_rowsX ka M c X m hx qx D C Q=lin3xb7_level.rowsX ka M c X m hx qx D C Q.
Proof. unfold v_xb7_level_rowsX,lin3xb7_level.rowsX. cbv zeta. eqv ltac:(rewrite ?lin3ya2_line.numsXN_0). Qed.
Definition v_xb7_level_tableX := ltac:(let b:=eval cbv delta [lin3xb7_level.tableX] in lin3xb7_level.tableX in let b:=eval pattern lin3xb7_level.rowsX in b in match b with ?G _ => let r:=eval cbv beta in (G v_xb7_level_rowsX) in exact r end).
Lemma v_xb7_level_tableX_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_xb7_level_tableX N r=lin3xb7_level.tableX N r.
Proof. unfold v_xb7_level_tableX,lin3xb7_level.tableX. cbv zeta. eqv ltac:(rewrite ?v_xb7_level_rowsX_ok). Qed.
Definition v_xb7_level_baseX := ltac:(let b:=eval cbv delta [lin3xb7_level.baseX] in lin3xb7_level.baseX in let b:=eval pattern lin3xb7_level.rootsX,lin3xb7_level.tableX in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_xb7_level_rootsX v_xb7_level_tableX) in exact r end).
Lemma v_xb7_level_baseX_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_xb7_level_baseX N r=lin3xb7_level.baseX N r.
Proof. unfold v_xb7_level_baseX,lin3xb7_level.baseX. cbv zeta. eqv ltac:(rewrite ?v_xb7_level_rootsX_ok,?v_xb7_level_tableX_ok). Qed.
Definition v_xb7_level_crossLine := ltac:(let b:=eval cbv delta [lin3xb7_level.crossLine] in lin3xb7_level.crossLine in let b:=eval pattern lin3w48_c_y01g_num.twoT,lin3xb7_level.baseX in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_twoT v_xb7_level_baseX) in exact r end).
Lemma v_xb7_level_crossLine_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_xb7_level_crossLine N r=lin3xb7_level.crossLine N r.
Proof. unfold v_xb7_level_crossLine,lin3xb7_level.crossLine. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_twoT_ok,?v_xb7_level_baseX_ok). Qed.
Definition v_xd0_level_shortBase := ltac:(let b:=eval cbv delta [lin3xd0_level.shortBase] in lin3xd0_level.shortBase in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3xd0_num.shortT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_xd0_num_shortT) in exact r end).
Lemma v_xd0_level_shortBase_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) (rows : bool) : v_xd0_level_shortBase N r rows=lin3xd0_level.shortBase N r rows.
Proof. unfold v_xd0_level_shortBase,lin3xd0_level.shortBase. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_xd0_num_shortT_ok). Qed.
Definition v_xd0_level_shortLineF := ltac:(let b:=eval cbv delta [lin3xd0_level.shortLineF] in lin3xd0_level.shortLineF in let b:=eval pattern lin3w48_c_y01g_num.fullT,lin3xd0_level.shortBase,lin3w48_linefast.rowsF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fullT v_xd0_level_shortBase v_w48_linefast_rowsF) in exact r end).
Lemma v_xd0_level_shortLineF_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_xd0_level_shortLineF N r=lin3xd0_level.shortLineF N r.
Proof. unfold v_xd0_level_shortLineF,lin3xd0_level.shortLineF. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_fullT_ok,?v_xd0_level_shortBase_ok,?v_w48_linefast_rowsF_ok). Qed.
Definition v_xk6_level_passStop := ltac:(let b:=eval cbv delta [lin3xk6_level.passStop] in lin3xk6_level.passStop in let b:=eval pattern lin3ex6u_base.stopT in b in match b with ?G _ => let r:=eval cbv beta in (G q_ex6u_base_stopT) in exact r end).
Lemma v_xk6_level_passStop_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xk6_level_passStop N r=lin3xk6_level.passStop N r.
Proof. unfold v_xk6_level_passStop,lin3xk6_level.passStop. cbv zeta. eqv ltac:(rewrite ?q_ex6u_base_stopT_ok). Qed.
Definition v_xk6_num_rowsTN := ltac:(let b:=eval cbv delta [lin3xk6_num.rowsTN] in lin3xk6_num.rowsTN in let b:=eval pattern lin3xk6_num.numsTN in b in match b with ?G _ => let r:=eval cbv beta in (G numsNN) in exact r end).
Lemma v_xk6_num_rowsTN_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : v_xk6_num_rowsTN ka M c X m hx qx D C Q=lin3xk6_num.rowsTN ka M c X m hx qx D C Q.
Proof. unfold v_xk6_num_rowsTN,lin3xk6_num.rowsTN. cbv zeta. eqv ltac:(rewrite ?lin3ya2_line.numsNN_s). Qed.
Definition v_xk6_level_tableTN := ltac:(let b:=eval cbv delta [lin3xk6_level.tableTN] in lin3xk6_level.tableTN in let b:=eval pattern lin3xk6_num.rowsTN in b in match b with ?G _ => let r:=eval cbv beta in (G v_xk6_num_rowsTN) in exact r end).
Lemma v_xk6_level_tableTN_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xk6_level_tableTN N r=lin3xk6_level.tableTN N r.
Proof. unfold v_xk6_level_tableTN,lin3xk6_level.tableTN. cbv zeta. eqv ltac:(rewrite ?v_xk6_num_rowsTN_ok). Qed.
Definition v_xk6_level_baseTN := ltac:(let b:=eval cbv delta [lin3xk6_level.baseTN] in lin3xk6_level.baseTN in let b:=eval pattern lin3xe5_level.rootsT32,lin3xk6_level.tableTN in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_level_rootsT32 v_xk6_level_tableTN) in exact r end).
Lemma v_xk6_level_baseTN_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xk6_level_baseTN N r=lin3xk6_level.baseTN N r.
Proof. unfold v_xk6_level_baseTN,lin3xk6_level.baseTN. cbv zeta. eqv ltac:(rewrite ?q_xe5_level_rootsT32_ok,?v_xk6_level_tableTN_ok). Qed.
Definition v_xk6_level_lineRowL := ltac:(let b:=eval cbv delta [lin3xk6_level.lineRowL] in lin3xk6_level.lineRowL in let b:=eval pattern lin3xk6_level.passStop,lin3xk6_level.baseTN in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_xk6_level_passStop v_xk6_level_baseTN) in exact r end).
Lemma v_xk6_level_lineRowL_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xk6_level_lineRowL N r=lin3xk6_level.lineRowL N r.
Proof. unfold v_xk6_level_lineRowL,lin3xk6_level.lineRowL. cbv zeta. eqv ltac:(rewrite ?v_xk6_level_passStop_ok,?v_xk6_level_baseTN_ok). Qed.
Definition v_xg3_num_rowsMF3 := ltac:(let b:=eval cbv delta [lin3xg3_num.rowsMF3] in lin3xg3_num.rowsMF3 in let b:=eval pattern lin3xg3_num.numsF3 in b in match b with ?G _ => let r:=eval cbv beta in (G nums3N) in exact r end).
Lemma v_xg3_num_rowsMF3_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : v_xg3_num_rowsMF3 ka M c X m hx qx D C Q=lin3xg3_num.rowsMF3 ka M c X m hx qx D C Q.
Proof. unfold v_xg3_num_rowsMF3,lin3xg3_num.rowsMF3. cbv zeta. eqv ltac:(rewrite ?nums3N_ok). Qed.
Definition v_xg3_level_baseSF := ltac:(let b:=eval cbv delta [lin3xg3_level.baseSF] in lin3xg3_level.baseSF in let b:=eval pattern lin3xg3_level.rootsS,lin3xg3_num.rowsMF3 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xg3_level_rootsS v_xg3_num_rowsMF3) in exact r end).
Lemma v_xg3_level_baseSF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xg3_level_baseSF N r=lin3xg3_level.baseSF N r.
Proof. unfold v_xg3_level_baseSF,lin3xg3_level.baseSF. cbv zeta. eqv ltac:(rewrite ?q_xg3_level_rootsS_ok,?v_xg3_num_rowsMF3_ok). Qed.
Definition v_xi3_level_collSF := ltac:(let b:=eval cbv delta [lin3xi3_level.collSF] in lin3xi3_level.collSF in let b:=eval pattern lin3xi3_level.collT,lin3xg3_level.baseSF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xi3_level_collT v_xg3_level_baseSF) in exact r end).
Lemma v_xi3_level_collSF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xi3_level_collSF N r=lin3xi3_level.collSF N r.
Proof. unfold v_xi3_level_collSF,lin3xi3_level.collSF. cbv zeta. eqv ltac:(rewrite ?q_xi3_level_collT_ok,?v_xg3_level_baseSF_ok). Qed.
Definition v_xg3_level_lineSF := ltac:(let b:=eval cbv delta [lin3xg3_level.lineSF] in lin3xg3_level.lineSF in let b:=eval pattern lin3ex6u_base.stopT,lin3xg3_level.baseSF,lin3w48_c_y01g_num.fourT,lin3w48_c_y01g_num.liftT,lin3xg3_level.switchT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT v_xg3_level_baseSF q_w48_c_y01g_num_fourT q_w48_c_y01g_num_liftT q_xg3_level_switchT) in exact r end).
Lemma v_xg3_level_lineSF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xg3_level_lineSF N r=lin3xg3_level.lineSF N r.
Proof. unfold v_xg3_level_lineSF,lin3xg3_level.lineSF. cbv zeta. eqv ltac:(rewrite ?q_ex6u_base_stopT_ok,?v_xg3_level_baseSF_ok,?q_w48_c_y01g_num_fourT_ok,?q_w48_c_y01g_num_liftT_ok,?q_xg3_level_switchT_ok). Qed.
Definition v_exe_occ_tableO := ltac:(let b:=eval cbv delta [lin3exe_occ.tableO] in lin3exe_occ.tableO in let b:=eval pattern lin3ex6u_base.rowsT in b in match b with ?G _ => let r:=eval cbv beta in (G v_ex6u_base_rowsT) in exact r end).
Lemma v_exe_occ_tableO_ok (N : nat) (r : lin3exe_occ.OccLevel) : v_exe_occ_tableO N r=lin3exe_occ.tableO N r.
Proof. unfold v_exe_occ_tableO,lin3exe_occ.tableO. cbv zeta. eqv ltac:(rewrite ?v_ex6u_base_rowsT_ok). Qed.
Definition v_exe_occ_levelT := ltac:(let b:=eval cbv delta [lin3exe_occ.levelT] in lin3exe_occ.levelT in let b:=eval pattern lin3w48_c_y01g_num.fourT,lin3exe_occ.rootO,lin3exe_occ.tableO in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fourT q_exe_occ_rootO v_exe_occ_tableO) in exact r end).
Lemma v_exe_occ_levelT_ok (N : nat) (r : lin3exe_occ.OccLevel) : v_exe_occ_levelT N r=lin3exe_occ.levelT N r.
Proof. unfold v_exe_occ_levelT,lin3exe_occ.levelT. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_fourT_ok,?q_exe_occ_rootO_ok,?v_exe_occ_tableO_ok). Qed.
