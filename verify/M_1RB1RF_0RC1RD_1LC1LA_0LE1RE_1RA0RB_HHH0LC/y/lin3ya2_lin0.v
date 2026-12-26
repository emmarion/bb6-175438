From L3 Require lin3ex6u_base.
From L3 Require lin3ex6u_level.
From L3 Require lin3exe_level.
From L3 Require lin3w48_c_y01g_num.
From L3 Require lin3w48_c_y01h_level.
From L3 Require lin3w48_c_y01h_three.
From L3 Require lin3w48_linefast.
From L3 Require lin3x43_level.
From L3 Require lin3x75_level.
From L3 Require lin3x91_level.
From L3 Require lin3x91_num.
From L3 Require lin3xb4_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_line.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xt5_line.
From L3 Require Import lin3ya2_line0.
From L3 Require Import lin3xg8_tac.
(* lin3ya2_lin0: the fast copies of five early LINE checkers (levels 97 to 161); no import of this file reaches a level file *)
Local Open Scope Z_scope.
Ltac eqv rw := eqs rw;repeat (match goal with |- context[match ?x with _ => _ end] => is_var x;destruct x end;eqs rw).
Definition v_w48_c_y01h_level_stopT := ltac:(let b:=eval cbv delta [lin3w48_c_y01h_level.stopT] in lin3w48_c_y01h_level.stopT in let b:=eval pattern lin3w48_c_y01g_num.oneT,lin3w48_c_y01g_num.twoT,lin3w48_c_y01g_num.fourT,lin3w48_c_y01g_num.shortT,lin3w48_c_y01g_num.fullT,lin3w48_c_y01g_num.liftT,lin3w48_c_y01h_three.threeT in b in match b with ?G _ _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_oneT q_w48_c_y01g_num_twoT q_w48_c_y01g_num_fourT q_w48_c_y01g_num_shortT q_w48_c_y01g_num_fullT q_w48_c_y01g_num_liftT q_w48_c_y01h_three_threeT) in exact r end).
Lemma v_w48_c_y01h_level_stopT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_w48_c_y01h_level_stopT N r=lin3w48_c_y01h_level.stopT N r.
Proof. unfold v_w48_c_y01h_level_stopT,lin3w48_c_y01h_level.stopT. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_oneT_ok,?q_w48_c_y01g_num_twoT_ok,?q_w48_c_y01g_num_fourT_ok,?q_w48_c_y01g_num_shortT_ok,?q_w48_c_y01g_num_fullT_ok,?q_w48_c_y01g_num_liftT_ok,?q_w48_c_y01h_three_threeT_ok). Qed.
Definition v_w48_c_y01h_level_rowsT := ltac:(let b:=eval cbv delta [lin3w48_c_y01h_level.rowsT] in lin3w48_c_y01h_level.rowsT in let b:=eval pattern lin3w48_c_y01h_level.numsT in b in match b with ?G _ => let r:=eval cbv beta in (G numsN) in exact r end).
Lemma v_w48_c_y01h_level_rowsT_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : v_w48_c_y01h_level_rowsT ka M c X m hx qx D C Q=lin3w48_c_y01h_level.rowsT ka M c X m hx qx D C Q.
Proof. unfold v_w48_c_y01h_level_rowsT,lin3w48_c_y01h_level.rowsT. cbv zeta. eqv ltac:(rewrite ?lin3ya2_line0.numsN_0). Qed.
Definition v_w48_c_y01h_level_tableT := ltac:(let b:=eval cbv delta [lin3w48_c_y01h_level.tableT] in lin3w48_c_y01h_level.tableT in let b:=eval pattern lin3w48_c_y01h_level.rowsT in b in match b with ?G _ => let r:=eval cbv beta in (G v_w48_c_y01h_level_rowsT) in exact r end).
Lemma v_w48_c_y01h_level_tableT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_w48_c_y01h_level_tableT N r=lin3w48_c_y01h_level.tableT N r.
Proof. unfold v_w48_c_y01h_level_tableT,lin3w48_c_y01h_level.tableT. cbv zeta. eqv ltac:(rewrite ?v_w48_c_y01h_level_rowsT_ok). Qed.
Definition v_w48_c_y01h_level_baseT := ltac:(let b:=eval cbv delta [lin3w48_c_y01h_level.baseT] in lin3w48_c_y01h_level.baseT in let b:=eval pattern lin3w48_c_y01h_level.rootsT,lin3w48_c_y01h_level.tableT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01h_level_rootsT v_w48_c_y01h_level_tableT) in exact r end).
Lemma v_w48_c_y01h_level_baseT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_w48_c_y01h_level_baseT N r=lin3w48_c_y01h_level.baseT N r.
Proof. unfold v_w48_c_y01h_level_baseT,lin3w48_c_y01h_level.baseT. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01h_level_rootsT_ok,?v_w48_c_y01h_level_tableT_ok). Qed.
Definition v_w48_c_y01h_level_lineT := ltac:(let b:=eval cbv delta [lin3w48_c_y01h_level.lineT] in lin3w48_c_y01h_level.lineT in let b:=eval pattern lin3w48_c_y01h_level.stopT,lin3w48_c_y01h_level.baseT in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_w48_c_y01h_level_stopT v_w48_c_y01h_level_baseT) in exact r end).
Lemma v_w48_c_y01h_level_lineT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_w48_c_y01h_level_lineT N r=lin3w48_c_y01h_level.lineT N r.
Proof. unfold v_w48_c_y01h_level_lineT,lin3w48_c_y01h_level.lineT. cbv zeta. eqv ltac:(rewrite ?v_w48_c_y01h_level_stopT_ok,?v_w48_c_y01h_level_baseT_ok). Qed.
Definition v_x91_level_rootT := ltac:(let b:=eval cbv delta [lin3x91_level.rootT] in lin3x91_level.rootT in let b:=eval pattern lin3x91_num.rootT,lin3w48_c_y01g_num.leanT,lin3w48_c_y01g_num.emptyT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_x91_num_rootT q_w48_c_y01g_num_leanT q_w48_c_y01g_num_emptyT) in exact r end).
Lemma v_x91_level_rootT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_x91_level_rootT N r=lin3x91_level.rootT N r.
Proof. unfold v_x91_level_rootT,lin3x91_level.rootT. cbv zeta. eqv ltac:(rewrite ?q_x91_num_rootT_ok,?q_w48_c_y01g_num_leanT_ok,?q_w48_c_y01g_num_emptyT_ok). Qed.
Definition v_ex6u_base_rowsT := ltac:(let b:=eval cbv delta [lin3ex6u_base.rowsT] in lin3ex6u_base.rowsT in let b:=eval pattern lin3ex6u_base.numsT in b in match b with ?G _ => let r:=eval cbv beta in (G numsN) in exact r end).
Lemma v_ex6u_base_rowsT_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : v_ex6u_base_rowsT ka M c X m hx qx D C Q=lin3ex6u_base.rowsT ka M c X m hx qx D C Q.
Proof. unfold v_ex6u_base_rowsT,lin3ex6u_base.rowsT. cbv zeta. eqv ltac:(rewrite ?lin3ya2_line0.numsN_s). Qed.
Definition v_ex6u_base_tableT := ltac:(let b:=eval cbv delta [lin3ex6u_base.tableT] in lin3ex6u_base.tableT in let b:=eval pattern lin3ex6u_base.rowsT in b in match b with ?G _ => let r:=eval cbv beta in (G v_ex6u_base_rowsT) in exact r end).
Lemma v_ex6u_base_tableT_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_ex6u_base_tableT N r=lin3ex6u_base.tableT N r.
Proof. unfold v_ex6u_base_tableT,lin3ex6u_base.tableT. cbv zeta. eqv ltac:(rewrite ?v_ex6u_base_rowsT_ok). Qed.
Definition v_x43_level_liftBase := ltac:(let b:=eval cbv delta [lin3x43_level.liftBase] in lin3x43_level.liftBase in let b:=eval pattern lin3w48_c_y01h_level.rootsT,lin3w48_c_y01h_level.tableT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01h_level_rootsT v_w48_c_y01h_level_tableT) in exact r end).
Lemma v_x43_level_liftBase_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_x43_level_liftBase N r=lin3x43_level.liftBase N r.
Proof. unfold v_x43_level_liftBase,lin3x43_level.liftBase. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01h_level_rootsT_ok,?v_w48_c_y01h_level_tableT_ok). Qed.
Definition v_x43_level_liftLine := ltac:(let b:=eval cbv delta [lin3x43_level.liftLine] in lin3x43_level.liftLine in let b:=eval pattern lin3w48_c_y01h_level.stopT,lin3x43_level.liftBase in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_w48_c_y01h_level_stopT v_x43_level_liftBase) in exact r end).
Lemma v_x43_level_liftLine_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_x43_level_liftLine N r=lin3x43_level.liftLine N r.
Proof. unfold v_x43_level_liftLine,lin3x43_level.liftLine. cbv zeta. eqv ltac:(rewrite ?v_w48_c_y01h_level_stopT_ok,?v_x43_level_liftBase_ok). Qed.
Definition v_exe_level_liftBase := ltac:(let b:=eval cbv delta [lin3exe_level.liftBase] in lin3exe_level.liftBase in let b:=eval pattern lin3ex6u_level.rootsT,lin3ex6u_base.tableT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_level_rootsT v_ex6u_base_tableT) in exact r end).
Lemma v_exe_level_liftBase_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_exe_level_liftBase N r=lin3exe_level.liftBase N r.
Proof. unfold v_exe_level_liftBase,lin3exe_level.liftBase. cbv zeta. eqv ltac:(rewrite ?q_ex6u_level_rootsT_ok,?v_ex6u_base_tableT_ok). Qed.
Definition v_exe_level_liftLine := ltac:(let b:=eval cbv delta [lin3exe_level.liftLine] in lin3exe_level.liftLine in let b:=eval pattern lin3ex6u_base.stopT,lin3exe_level.liftBase in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT v_exe_level_liftBase) in exact r end).
Lemma v_exe_level_liftLine_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_exe_level_liftLine N r=lin3exe_level.liftLine N r.
Proof. unfold v_exe_level_liftLine,lin3exe_level.liftLine. cbv zeta. eqv ltac:(rewrite ?q_ex6u_base_stopT_ok,?v_exe_level_liftBase_ok). Qed.
Definition v_xb4_level_rootsZ := ltac:(let b:=eval cbv delta [lin3xb4_level.rootsZ] in lin3xb4_level.rootsZ in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3y03_num.geT,lin3y03_num.ltT,lin3x91_level.rootT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_y03_num_geT q_y03_num_ltT v_x91_level_rootT) in exact r end).
Lemma v_xb4_level_rootsZ_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_xb4_level_rootsZ N r=lin3xb4_level.rootsZ N r.
Proof. unfold v_xb4_level_rootsZ,lin3xb4_level.rootsZ. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_y03_num_geT_ok,?q_y03_num_ltT_ok,?v_x91_level_rootT_ok). Qed.
Definition v_xb4_level_zeroBase := ltac:(let b:=eval cbv delta [lin3xb4_level.zeroBase] in lin3xb4_level.zeroBase in let b:=eval pattern lin3xb4_level.rootsZ,lin3w48_c_y01h_level.tableT in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_xb4_level_rootsZ v_w48_c_y01h_level_tableT) in exact r end).
Lemma v_xb4_level_zeroBase_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_xb4_level_zeroBase N r=lin3xb4_level.zeroBase N r.
Proof. unfold v_xb4_level_zeroBase,lin3xb4_level.zeroBase. cbv zeta. eqv ltac:(rewrite ?v_xb4_level_rootsZ_ok,?v_w48_c_y01h_level_tableT_ok). Qed.
Definition v_xb4_level_liftZero := ltac:(let b:=eval cbv delta [lin3xb4_level.liftZero] in lin3xb4_level.liftZero in let b:=eval pattern lin3w48_c_y01h_level.stopT,lin3xb4_level.zeroBase in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_w48_c_y01h_level_stopT v_xb4_level_zeroBase) in exact r end).
Lemma v_xb4_level_liftZero_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_xb4_level_liftZero N r=lin3xb4_level.liftZero N r.
Proof. unfold v_xb4_level_liftZero,lin3xb4_level.liftZero. cbv zeta. eqv ltac:(rewrite ?v_w48_c_y01h_level_stopT_ok,?v_xb4_level_zeroBase_ok). Qed.
Definition v_x75_level_oneWideT := ltac:(let b:=eval cbv delta [lin3x75_level.oneWideT] in lin3x75_level.oneWideT in let b:=eval pattern lin3w48_c_y01g_num.overT in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_overT) in exact r end).
Lemma v_x75_level_oneWideT_ok (k : nat) (Q : BinNums.Z) : v_x75_level_oneWideT k Q=lin3x75_level.oneWideT k Q.
Proof. unfold v_x75_level_oneWideT,lin3x75_level.oneWideT. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_overT_ok). Qed.
Definition v_w48_linefast_rowsF := ltac:(let b:=eval cbv delta [lin3w48_linefast.rowsF] in lin3w48_linefast.rowsF in let b:=eval pattern lin3w48_linefast.numsF in b in match b with ?G _ => let r:=eval cbv beta in (G numsN) in exact r end).
Lemma v_w48_linefast_rowsF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : v_w48_linefast_rowsF ka M c X m hx qx D C Q=lin3w48_linefast.rowsF ka M c X m hx qx D C Q.
Proof. unfold v_w48_linefast_rowsF,lin3w48_linefast.rowsF. cbv zeta. eqv ltac:(rewrite ?lin3ya2_line0.numsN_f0). Qed.
Definition v_w48_linefast_tableF := ltac:(let b:=eval cbv delta [lin3w48_linefast.tableF] in lin3w48_linefast.tableF in let b:=eval pattern lin3w48_linefast.rowsF in b in match b with ?G _ => let r:=eval cbv beta in (G v_w48_linefast_rowsF) in exact r end).
Lemma v_w48_linefast_tableF_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_w48_linefast_tableF N r=lin3w48_linefast.tableF N r.
Proof. unfold v_w48_linefast_tableF,lin3w48_linefast.tableF. cbv zeta. eqv ltac:(rewrite ?v_w48_linefast_rowsF_ok). Qed.
Definition v_w48_linefast_baseF := ltac:(let b:=eval cbv delta [lin3w48_linefast.baseF] in lin3w48_linefast.baseF in let b:=eval pattern lin3w48_c_y01h_level.rootsT,lin3w48_linefast.tableF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01h_level_rootsT v_w48_linefast_tableF) in exact r end).
Lemma v_w48_linefast_baseF_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_w48_linefast_baseF N r=lin3w48_linefast.baseF N r.
Proof. unfold v_w48_linefast_baseF,lin3w48_linefast.baseF. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01h_level_rootsT_ok,?v_w48_linefast_tableF_ok). Qed.
Definition v_x75_level_lineOneT := ltac:(let b:=eval cbv delta [lin3x75_level.lineOneT] in lin3x75_level.lineOneT in let b:=eval pattern lin3x75_level.oneWideT,lin3w48_linefast.baseF in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_x75_level_oneWideT v_w48_linefast_baseF) in exact r end).
Lemma v_x75_level_lineOneT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : v_x75_level_lineOneT N r=lin3x75_level.lineOneT N r.
Proof. unfold v_x75_level_lineOneT,lin3x75_level.lineOneT. cbv zeta. eqv ltac:(rewrite ?v_x75_level_oneWideT_ok,?v_w48_linefast_baseF_ok). Qed.
