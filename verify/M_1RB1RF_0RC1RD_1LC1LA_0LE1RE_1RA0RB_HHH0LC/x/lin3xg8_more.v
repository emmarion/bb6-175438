(* lin3xg8_more (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xg3_level.lineSF, lin3xe4_kid.kidM, lin3xd9_reg.prodM, lin3xg0_reg.swT, lin3xf4_level.lineUF, lin3xd3_level.liftAllF.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  52 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3e27_geo.
From L3 Require lin3e83_law.
From L3 Require lin3ex4_reg.
From L3 Require lin3ex6u_base.
From L3 Require lin3ex6u_fast.
From L3 Require lin3i04_start.
From L3 Require lin3i20_start.
From L3 Require lin3w08_pow.
From L3 Require lin3w48_c_w11_tests.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_c_y01g_fast.
From L3 Require lin3w48_c_y01g_num.
From L3 Require lin3w48_c_y01h_level.
From L3 Require lin3w48_fast.
From L3 Require lin3w48_linefast.
From L3 Require lin3w48_pow.
From L3 Require lin3x43_level.
From L3 Require lin3xd3_level.
From L3 Require lin3xd7_reg.
From L3 Require lin3xd9_reg.
From L3 Require lin3xe1_wire.
From L3 Require lin3xe4_kid.
From L3 Require lin3xe4_miss.
From L3 Require lin3xe5_level.
From L3 Require lin3xe5_num.
From L3 Require lin3xf2_num.
From L3 Require lin3xf4_cap.
From L3 Require lin3xf4_level.
From L3 Require lin3xf4_num.
From L3 Require lin3xg0_reg.
From L3 Require lin3xg3_level.
From L3 Require lin3xg3_num.
From L3 Require lin3xg3_root.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From L3 Require lin3y04_switch.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_line.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xg3_root_underL := ltac:(let b:=eval cbv delta [lin3xg3_root.underL] in lin3xg3_root.underL in let b:=eval pattern lin3w48_c_y01g_num.underRT in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underRT) in exact r end).
Lemma q_xg3_root_underL_ok (k : nat) (a : BinNums.Z) : q_xg3_root_underL k a=lin3xg3_root.underL k a.
Proof. unfold q_xg3_root_underL,lin3xg3_root.underL. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underRT_ok). Qed.
Definition q_xg3_root_leanT99 := ltac:(let b:=eval cbv delta [lin3xg3_root.leanT99] in lin3xg3_root.leanT99 in let b:=eval pattern lin3w48_c_y01g_num.beforeT,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD,lin3xg3_root.underL in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_beforeT q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD q_xg3_root_underL) in exact r end).
Lemma q_xg3_root_leanT99_ok (k : nat) (a : BinNums.Z) : q_xg3_root_leanT99 k a=lin3xg3_root.leanT99 k a.
Proof. unfold q_xg3_root_leanT99,lin3xg3_root.leanT99. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_beforeT_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok,?q_xg3_root_underL_ok). Qed.
Definition q_xg3_level_rootS := ltac:(let b:=eval cbv delta [lin3xg3_level.rootS] in lin3xg3_level.rootS in let b:=eval pattern lin3xe5_level.rootT32,lin3xg3_root.leanT99 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_level_rootT32 q_xg3_root_leanT99) in exact r end).
Lemma q_xg3_level_rootS_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xg3_level_rootS N r=lin3xg3_level.rootS N r.
Proof. unfold q_xg3_level_rootS,lin3xg3_level.rootS. cbv zeta. eqs ltac:(rewrite ?q_xe5_level_rootT32_ok,?q_xg3_root_leanT99_ok). Qed.
Definition q_xg3_level_rootsS := ltac:(let b:=eval cbv delta [lin3xg3_level.rootsS] in lin3xg3_level.rootsS in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3xg3_level.rootS in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_xg3_level_rootS) in exact r end).
Lemma q_xg3_level_rootsS_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xg3_level_rootsS N r=lin3xg3_level.rootsS N r.
Proof. unfold q_xg3_level_rootsS,lin3xg3_level.rootsS. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_xg3_level_rootS_ok). Qed.
Definition q_xg3_num_topF3 := ltac:(let b:=eval cbv delta [lin3xg3_num.topF3] in lin3xg3_num.topF3 in let b:=eval pattern lin3ex6u_fast.tightE in b in match b with ?G _ => let r:=eval cbv beta in (G q_ex6u_fast_tightE) in exact r end).
Lemma q_xg3_num_topF3_ok (X : BinNums.Z) (D : list BinNums.Z) (e : lin3w48_fast.ent) : q_xg3_num_topF3 X D e=lin3xg3_num.topF3 X D e.
Proof. unfold q_xg3_num_topF3,lin3xg3_num.topF3. cbv zeta. eqs ltac:(rewrite ?q_ex6u_fast_tightE_ok). Qed.
Definition q_xg3_num_numsF3 := ltac:(let b:=eval cbv delta [lin3xg3_num.numsF3] in lin3xg3_num.numsF3 in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.getE,lin3ex6u_fast.tightE,lin3xg3_num.topF3,lin3ex6u_fast.cornE,lin3xe5_num.cutF1 in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_ex6u_fast_tightE q_xg3_num_topF3 q_ex6u_fast_cornE q_xe5_num_cutF1) in exact r end).
Lemma q_xg3_num_numsF3_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) : q_xg3_num_numsF3 ka M c X m hx qx D=lin3xg3_num.numsF3 ka M c X m hx qx D.
Proof. unfold q_xg3_num_numsF3,lin3xg3_num.numsF3. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_getE_ok,?q_ex6u_fast_tightE_ok,?q_xg3_num_topF3_ok,?q_ex6u_fast_cornE_ok,?q_xe5_num_cutF1_ok). Qed.
Definition q_xg3_num_rowsMF3 := ltac:(let b:=eval cbv delta [lin3xg3_num.rowsMF3] in lin3xg3_num.rowsMF3 in let b:=eval pattern lin3xg3_num.numsF3 in b in match b with ?G _ => let r:=eval cbv beta in (G q_xg3_num_numsF3) in exact r end).
Lemma q_xg3_num_rowsMF3_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : q_xg3_num_rowsMF3 ka M c X m hx qx D C Q=lin3xg3_num.rowsMF3 ka M c X m hx qx D C Q.
Proof. unfold q_xg3_num_rowsMF3,lin3xg3_num.rowsMF3. cbv zeta. eqs ltac:(rewrite ?q_xg3_num_numsF3_ok). Qed.
Definition q_xg3_level_baseSF := ltac:(let b:=eval cbv delta [lin3xg3_level.baseSF] in lin3xg3_level.baseSF in let b:=eval pattern lin3xg3_level.rootsS,lin3xg3_num.rowsMF3 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xg3_level_rootsS q_xg3_num_rowsMF3) in exact r end).
Lemma q_xg3_level_baseSF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xg3_level_baseSF N r=lin3xg3_level.baseSF N r.
Proof. unfold q_xg3_level_baseSF,lin3xg3_level.baseSF. cbv zeta. eqs ltac:(rewrite ?q_xg3_level_rootsS_ok,?q_xg3_num_rowsMF3_ok). Qed.
Definition q_xg3_level_switchT := ltac:(let b:=eval cbv delta [lin3xg3_level.switchT] in lin3xg3_level.switchT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_xg3_level_switchT_ok (k : nat) (Q : BinNums.Z) : q_xg3_level_switchT k Q=lin3xg3_level.switchT k Q.
Proof. unfold q_xg3_level_switchT,lin3xg3_level.switchT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_xg3_level_lineSF := ltac:(let b:=eval cbv delta [lin3xg3_level.lineSF] in lin3xg3_level.lineSF in let b:=eval pattern lin3ex6u_base.stopT,lin3xg3_level.baseSF,lin3w48_c_y01g_num.fourT,lin3w48_c_y01g_num.liftT,lin3xg3_level.switchT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_xg3_level_baseSF q_w48_c_y01g_num_fourT q_w48_c_y01g_num_liftT q_xg3_level_switchT) in exact r end).
Lemma q_xg3_level_lineSF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xg3_level_lineSF N r=lin3xg3_level.lineSF N r.
Proof. unfold q_xg3_level_lineSF,lin3xg3_level.lineSF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_xg3_level_baseSF_ok,?q_w48_c_y01g_num_fourT_ok,?q_w48_c_y01g_num_liftT_ok,?q_xg3_level_switchT_ok). Qed.
Definition q_xe4_miss_fineP := ltac:(let b:=eval cbv delta [lin3xe4_miss.fineP] in lin3xe4_miss.fineP in let b:=eval pattern lin3y03_num.pairU,lin3y03_num.powD2 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_pairU q_y03_num_powD2) in exact r end).
Lemma q_xe4_miss_fineP_ok (k : nat) (C L a f : BinNums.Z) : q_xe4_miss_fineP k C L a f=lin3xe4_miss.fineP k C L a f.
Proof. unfold q_xe4_miss_fineP,lin3xe4_miss.fineP. cbv zeta. eqs ltac:(rewrite ?q_y03_num_pairU_ok,?q_y03_num_powD2_ok). Qed.
Definition q_xe4_miss_missT := ltac:(let b:=eval cbv delta [lin3xe4_miss.missT] in lin3xe4_miss.missT in let b:=eval pattern lin3y03_num.limitP,lin3y03_num.aboveP,lin3y03_num.underP,lin3xe4_miss.fineP in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_limitP q_y03_num_aboveP q_y03_num_underP q_xe4_miss_fineP) in exact r end).
Lemma q_xe4_miss_missT_ok (k : nat) (C : BinNums.Z) : q_xe4_miss_missT k C=lin3xe4_miss.missT k C.
Proof. unfold q_xe4_miss_missT,lin3xe4_miss.missT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_limitP_ok,?q_y03_num_aboveP_ok,?q_y03_num_underP_ok,?q_xe4_miss_fineP_ok). Qed.
Definition q_xe4_kid_commonM := ltac:(let b:=eval cbv delta [lin3xe4_kid.commonM] in lin3xe4_kid.commonM in let b:=eval pattern lin3y03_num.stopT,lin3xe4_miss.missT,lin3y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xe4_miss_missT q_y03_level_rowsT) in exact r end).
Lemma q_xe4_kid_commonM_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xe4_kid_commonM n0 z r=lin3xe4_kid.commonM n0 z r.
Proof. unfold q_xe4_kid_commonM,lin3xe4_kid.commonM. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_xe4_miss_missT_ok,?q_y03_level_rowsT_ok). Qed.
Definition q_xe4_kid_kidM := ltac:(let b:=eval cbv delta [lin3xe4_kid.kidM] in lin3xe4_kid.kidM in let b:=eval pattern lin3xe4_kid.commonM,lin3y03_gap.ogapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe4_kid_commonM q_y03_gap_ogapT) in exact r end).
Lemma q_xe4_kid_kidM_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xe4_kid_kidM n0 z r=lin3xe4_kid.kidM n0 z r.
Proof. unfold q_xe4_kid_kidM,lin3xe4_kid.kidM. cbv zeta. eqs ltac:(rewrite ?q_xe4_kid_commonM_ok,?q_y03_gap_ogapT_ok). Qed.
Definition q_xd9_reg_mergeT := ltac:(let b:=eval cbv delta [lin3xd9_reg.mergeT] in lin3xd9_reg.mergeT in let b:=eval pattern lin3y03_num.leT,lin3y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_geT) in exact r end).
Lemma q_xd9_reg_mergeT_ok (k : nat) (Q : BinNums.Z) : q_xd9_reg_mergeT k Q=lin3xd9_reg.mergeT k Q.
Proof. unfold q_xd9_reg_mergeT,lin3xd9_reg.mergeT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_leT_ok,?q_y03_num_geT_ok). Qed.
Definition q_xd9_reg_commonM := ltac:(let b:=eval cbv delta [lin3xd9_reg.commonM] in lin3xd9_reg.commonM in let b:=eval pattern lin3xd9_reg.mergeT,lin3y03_num.rootT,lin3y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xd9_reg_mergeT q_y03_num_rootT q_y03_level_rowsT) in exact r end).
Lemma q_xd9_reg_commonM_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xd9_reg_commonM n0 z r=lin3xd9_reg.commonM n0 z r.
Proof. unfold q_xd9_reg_commonM,lin3xd9_reg.commonM. cbv zeta. eqs ltac:(rewrite ?q_xd9_reg_mergeT_ok,?q_y03_num_rootT_ok,?q_y03_level_rowsT_ok). Qed.
Definition q_xd9_reg_prodM := ltac:(let b:=eval cbv delta [lin3xd9_reg.prodM] in lin3xd9_reg.prodM in let b:=eval pattern lin3xd9_reg.commonM,lin3ex4_reg.dateK in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xd9_reg_commonM q_ex4_reg_dateK) in exact r end).
Lemma q_xd9_reg_prodM_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xd9_reg_prodM n0 z r=lin3xd9_reg.prodM n0 z r.
Proof. unfold q_xd9_reg_prodM,lin3xd9_reg.prodM. cbv zeta. eqs ltac:(rewrite ?q_xd9_reg_commonM_ok,?q_ex4_reg_dateK_ok). Qed.
Definition q_xg0_reg_tightT := ltac:(let b:=eval cbv delta [lin3xg0_reg.tightT] in lin3xg0_reg.tightT in let b:=eval pattern lin3y03_num.leT,lin3y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_geT) in exact r end).
Lemma q_xg0_reg_tightT_ok (k : nat) (Q : BinNums.Z) : q_xg0_reg_tightT k Q=lin3xg0_reg.tightT k Q.
Proof. unfold q_xg0_reg_tightT,lin3xg0_reg.tightT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_leT_ok,?q_y03_num_geT_ok). Qed.
Definition q_xg0_reg_roomT := ltac:(let b:=eval cbv delta [lin3xg0_reg.roomT] in lin3xg0_reg.roomT in let b:=eval pattern lin3y03_num.leT,lin3y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_geT) in exact r end).
Lemma q_xg0_reg_roomT_ok (k : nat) (Q : BinNums.Z) : q_xg0_reg_roomT k Q=lin3xg0_reg.roomT k Q.
Proof. unfold q_xg0_reg_roomT,lin3xg0_reg.roomT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_leT_ok,?q_y03_num_geT_ok). Qed.
Definition q_xg0_reg_gapT4 := ltac:(let b:=eval cbv delta [lin3xg0_reg.gapT4] in lin3xg0_reg.gapT4 in let b:=eval pattern lin3xg0_reg.tightT,lin3xg0_reg.roomT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xg0_reg_tightT q_xg0_reg_roomT) in exact r end).
Lemma q_xg0_reg_gapT4_ok (k : nat) (Q : BinNums.Z) : q_xg0_reg_gapT4 k Q=lin3xg0_reg.gapT4 k Q.
Proof. unfold q_xg0_reg_gapT4,lin3xg0_reg.gapT4. cbv zeta. eqs ltac:(rewrite ?q_xg0_reg_tightT_ok,?q_xg0_reg_roomT_ok). Qed.
Definition q_xg0_reg_rowR := ltac:(let b:=eval cbv delta [lin3xg0_reg.rowR] in lin3xg0_reg.rowR in let b:=eval pattern lin3ex4_reg.dateK,lin3y03_level.rowsT,lin3xd7_reg.rowL in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex4_reg_dateK q_y03_level_rowsT q_xd7_reg_rowL) in exact r end).
Lemma q_xg0_reg_rowR_ok (k z : nat) (r : lin3y03_level.RegLevel) : q_xg0_reg_rowR k z r=lin3xg0_reg.rowR k z r.
Proof. unfold q_xg0_reg_rowR,lin3xg0_reg.rowR. cbv zeta. eqs ltac:(rewrite ?q_ex4_reg_dateK_ok,?q_y03_level_rowsT_ok,?q_xd7_reg_rowL_ok). Qed.
Definition q_xg0_reg_swT := ltac:(let b:=eval cbv delta [lin3xg0_reg.swT] in lin3xg0_reg.swT in let b:=eval pattern lin3xg0_reg.gapT4,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xg0_reg_gapT4 q_y03_num_rootT q_xg0_reg_rowR) in exact r end).
Lemma q_xg0_reg_swT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xg0_reg_swT n0 z r=lin3xg0_reg.swT n0 z r.
Proof. unfold q_xg0_reg_swT,lin3xg0_reg.swT. cbv zeta. eqs ltac:(rewrite ?q_xg0_reg_gapT4_ok,?q_y03_num_rootT_ok,?q_xg0_reg_rowR_ok). Qed.
Definition q_w48_c_w11_tests_topU := ltac:(let b:=eval cbv delta [lin3w48_c_w11_tests.topU] in lin3w48_c_w11_tests.topU in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.lxU in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_lxU) in exact r end).
Lemma q_w48_c_w11_tests_topU_ok (j : nat) (X : BinNums.Z) : q_w48_c_w11_tests_topU j X=lin3w48_c_w11_tests.topU j X.
Proof. unfold q_w48_c_w11_tests_topU,lin3w48_c_w11_tests.topU. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_lxU_ok). Qed.
Definition q_w48_c_w11_tests_gD := ltac:(let b:=eval cbv delta [lin3w48_c_w11_tests.gD] in lin3w48_c_w11_tests.gD in let b:=eval pattern lin3w48_pow.mulD,lin3w48_c_w11_tests.zpD,lin3w48_pow.lamD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulDq zpDq q_w48_pow_lamD) in exact r end).
Lemma q_w48_c_w11_tests_gD_ok (j : nat) (U I : BinNums.Z) : q_w48_c_w11_tests_gD j U I=lin3w48_c_w11_tests.gD j U I.
Proof. unfold q_w48_c_w11_tests_gD,lin3w48_c_w11_tests.gD. cbv zeta. eqs ltac:(rewrite ?mulDq_ok,?zpDq_ok,?q_w48_pow_lamD_ok). Qed.
Definition q_w48_c_y01g_fast_highLZ := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_fast.highLZ] in lin3w48_c_y01g_fast.highLZ in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.topU,lin3w48_pow.mulD,lin3w48_c_w11_tests.gD,lin3w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_c_y01g_fast_highLZ_ok (k j : nat) (U I X : BinNums.Z) : q_w48_c_y01g_fast_highLZ k j U I X=lin3w48_c_y01g_fast.highLZ k j U I X.
Proof. unfold q_w48_c_y01g_fast_highLZ,lin3w48_c_y01g_fast.highLZ. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_topU_ok,?mulDq_ok,?q_w48_c_w11_tests_gD_ok,?q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_c_w11_tests_topD := ltac:(let b:=eval cbv delta [lin3w48_c_w11_tests.topD] in lin3w48_c_w11_tests.topD in let b:=eval pattern lin3w48_pow.mulD,lin3w48_pow.lamD in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulDq q_w48_pow_lamD) in exact r end).
Lemma q_w48_c_w11_tests_topD_ok (j : nat) (X : BinNums.Z) : q_w48_c_w11_tests_topD j X=lin3w48_c_w11_tests.topD j X.
Proof. unfold q_w48_c_w11_tests_topD,lin3w48_c_w11_tests.topD. cbv zeta. eqs ltac:(rewrite ?mulDq_ok,?q_w48_pow_lamD_ok). Qed.
Definition q_w48_c_y01g_fast_zeroLZ := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_fast.zeroLZ] in lin3w48_c_y01g_fast.zeroLZ in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3w48_c_w11_tests.lxU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_w48_c_w11_tests_lxU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_y01g_fast_zeroLZ_ok (k j : nat) (U X : BinNums.Z) : q_w48_c_y01g_fast_zeroLZ k j U X=lin3w48_c_y01g_fast.zeroLZ k j U X.
Proof. unfold q_w48_c_y01g_fast_zeroLZ,lin3w48_c_y01g_fast.zeroLZ. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok,?q_w48_c_w11_tests_lxU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xe5_num_cutT1 := ltac:(let b:=eval cbv delta [lin3xe5_num.cutT1] in lin3xe5_num.cutT1 in let b:=eval pattern lin3w48_c_y01g_fast.highLZ,lin3w48_c_y01g_fast.zeroLZ in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_fast_highLZ q_w48_c_y01g_fast_zeroLZ) in exact r end).
Lemma q_xe5_num_cutT1_ok (ka : nat) (X : BinNums.Z) (i : nat) (u mu : BinNums.Z) : q_xe5_num_cutT1 ka X i u mu=lin3xe5_num.cutT1 ka X i u mu.
Proof. unfold q_xe5_num_cutT1,lin3xe5_num.cutT1. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_fast_highLZ_ok,?q_w48_c_y01g_fast_zeroLZ_ok). Qed.
Definition q_w48_c_w11_tests_gU := ltac:(let b:=eval cbv delta [lin3w48_c_w11_tests.gU] in lin3w48_c_w11_tests.gU in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3w48_c_w11_tests.lxU in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_w48_c_w11_tests_lxU) in exact r end).
Lemma q_w48_c_w11_tests_gU_ok (j : nat) (U I : BinNums.Z) : q_w48_c_w11_tests_gU j U I=lin3w48_c_w11_tests.gU j U I.
Proof. unfold q_w48_c_w11_tests_gU,lin3w48_c_w11_tests.gU. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok,?q_w48_c_w11_tests_lxU_ok). Qed.
Definition q_xf4_cap_underGZ := ltac:(let b:=eval cbv delta [lin3xf4_cap.underGZ] in lin3xf4_cap.underGZ in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xf4_cap_underGZ_ok (k j : nat) (U I X : BinNums.Z) : q_xf4_cap_underGZ k j U I X=lin3xf4_cap.underGZ k j U I X.
Proof. unfold q_xf4_cap_underGZ,lin3xf4_cap.underGZ. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xf4_num_spentT := ltac:(let b:=eval cbv delta [lin3xf4_num.spentT] in lin3xf4_num.spentT in let b:=eval pattern lin3xe5_num.cutT1,lin3xf4_cap.underGZ in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_num_cutT1 q_xf4_cap_underGZ) in exact r end).
Lemma q_xf4_num_spentT_ok (ka : nat) (X u q mu : BinNums.Z) : q_xf4_num_spentT ka X u q mu=lin3xf4_num.spentT ka X u q mu.
Proof. unfold q_xf4_num_spentT,lin3xf4_num.spentT. cbv zeta. eqs ltac:(rewrite ?q_xe5_num_cutT1_ok,?q_xf4_cap_underGZ_ok). Qed.
Definition q_xf4_num_numsFU := ltac:(let b:=eval cbv delta [lin3xf4_num.numsFU] in lin3xf4_num.numsFU in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.getE,lin3ex6u_fast.tightE,lin3ex6u_fast.cornE,lin3xf4_num.spentT,lin3xe5_num.cutF1 in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_ex6u_fast_tightE q_ex6u_fast_cornE q_xf4_num_spentT q_xe5_num_cutF1) in exact r end).
Lemma q_xf4_num_numsFU_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) : q_xf4_num_numsFU ka M c X m hx qx D=lin3xf4_num.numsFU ka M c X m hx qx D.
Proof. unfold q_xf4_num_numsFU,lin3xf4_num.numsFU. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_getE_ok,?q_ex6u_fast_tightE_ok,?q_ex6u_fast_cornE_ok,?q_xf4_num_spentT_ok,?q_xe5_num_cutF1_ok). Qed.
Definition q_xf4_num_rowsFU := ltac:(let b:=eval cbv delta [lin3xf4_num.rowsFU] in lin3xf4_num.rowsFU in let b:=eval pattern lin3xf4_num.numsFU in b in match b with ?G _ => let r:=eval cbv beta in (G q_xf4_num_numsFU) in exact r end).
Lemma q_xf4_num_rowsFU_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : q_xf4_num_rowsFU ka M c X m hx qx D C Q=lin3xf4_num.rowsFU ka M c X m hx qx D C Q.
Proof. unfold q_xf4_num_rowsFU,lin3xf4_num.rowsFU. cbv zeta. eqs ltac:(rewrite ?q_xf4_num_numsFU_ok). Qed.
Definition q_xf4_level_baseFU := ltac:(let b:=eval cbv delta [lin3xf4_level.baseFU] in lin3xf4_level.baseFU in let b:=eval pattern lin3xe5_level.rootsT32,lin3xf4_num.rowsFU in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_level_rootsT32 q_xf4_num_rowsFU) in exact r end).
Lemma q_xf4_level_baseFU_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf4_level_baseFU N r=lin3xf4_level.baseFU N r.
Proof. unfold q_xf4_level_baseFU,lin3xf4_level.baseFU. cbv zeta. eqs ltac:(rewrite ?q_xe5_level_rootsT32_ok,?q_xf4_num_rowsFU_ok). Qed.
Definition q_xf4_level_lineLowF := ltac:(let b:=eval cbv delta [lin3xf4_level.lineLowF] in lin3xf4_level.lineLowF in let b:=eval pattern lin3w48_c_y01g_num.fourT,lin3xf4_level.baseFU in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fourT q_xf4_level_baseFU) in exact r end).
Lemma q_xf4_level_lineLowF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf4_level_lineLowF N r=lin3xf4_level.lineLowF N r.
Proof. unfold q_xf4_level_lineLowF,lin3xf4_level.lineLowF. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_fourT_ok,?q_xf4_level_baseFU_ok). Qed.
Definition q_xe5_num_rowsF1 := ltac:(let b:=eval cbv delta [lin3xe5_num.rowsF1] in lin3xe5_num.rowsF1 in let b:=eval pattern lin3xe5_num.numsF1 in b in match b with ?G _ => let r:=eval cbv beta in (G q_xe5_num_numsF1) in exact r end).
Lemma q_xe5_num_rowsF1_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : q_xe5_num_rowsF1 ka M c X m hx qx D C Q=lin3xe5_num.rowsF1 ka M c X m hx qx D C Q.
Proof. unfold q_xe5_num_rowsF1,lin3xe5_num.rowsF1. cbv zeta. eqs ltac:(rewrite ?q_xe5_num_numsF1_ok). Qed.
Definition q_xe5_level_baseF32 := ltac:(let b:=eval cbv delta [lin3xe5_level.baseF32] in lin3xe5_level.baseF32 in let b:=eval pattern lin3xe5_level.rootsT32,lin3xe5_num.rowsF1 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_level_rootsT32 q_xe5_num_rowsF1) in exact r end).
Lemma q_xe5_level_baseF32_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xe5_level_baseF32 N r=lin3xe5_level.baseF32 N r.
Proof. unfold q_xe5_level_baseF32,lin3xe5_level.baseF32. cbv zeta. eqs ltac:(rewrite ?q_xe5_level_rootsT32_ok,?q_xe5_num_rowsF1_ok). Qed.
Definition q_xe5_level_lineYF := ltac:(let b:=eval cbv delta [lin3xe5_level.lineYF] in lin3xe5_level.lineYF in let b:=eval pattern lin3ex6u_base.stopT,lin3xe5_level.baseF32,lin3w48_c_y01g_num.fourT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_xe5_level_baseF32 q_w48_c_y01g_num_fourT) in exact r end).
Lemma q_xe5_level_lineYF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xe5_level_lineYF N r=lin3xe5_level.lineYF N r.
Proof. unfold q_xe5_level_lineYF,lin3xe5_level.lineYF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_xe5_level_baseF32_ok,?q_w48_c_y01g_num_fourT_ok). Qed.
Definition q_xf4_level_lineUF := ltac:(let b:=eval cbv delta [lin3xf4_level.lineUF] in lin3xf4_level.lineUF in let b:=eval pattern lin3xf4_level.lineLowF,lin3xe5_level.lineYF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xf4_level_lineLowF q_xe5_level_lineYF) in exact r end).
Lemma q_xf4_level_lineUF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf4_level_lineUF N r=lin3xf4_level.lineUF N r.
Proof. unfold q_xf4_level_lineUF,lin3xf4_level.lineUF. cbv zeta. eqs ltac:(rewrite ?q_xf4_level_lineLowF_ok,?q_xe5_level_lineYF_ok). Qed.
Definition q_xd3_level_bandT := ltac:(let b:=eval cbv delta [lin3xd3_level.bandT] in lin3xd3_level.bandT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_xd3_level_bandT_ok (k : nat) (Q : BinNums.Z) : q_xd3_level_bandT k Q=lin3xd3_level.bandT k Q.
Proof. unfold q_xd3_level_bandT,lin3xd3_level.bandT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_w48_c_y01g_num_rootT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.rootT] in lin3w48_c_y01g_num.rootT in let b:=eval pattern lin3w48_c_y01g_num.evenT,lin3w48_c_y01g_num.oddT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_evenT q_w48_c_y01g_num_oddT) in exact r end).
Lemma q_w48_c_y01g_num_rootT_ok (k : nat) (m : BinNums.Z) (t0 : nat) : q_w48_c_y01g_num_rootT k m t0=lin3w48_c_y01g_num.rootT k m t0.
Proof. unfold q_w48_c_y01g_num_rootT,lin3w48_c_y01g_num.rootT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_evenT_ok,?q_w48_c_y01g_num_oddT_ok). Qed.
Definition q_w48_c_y01h_level_rootT := ltac:(let b:=eval cbv delta [lin3w48_c_y01h_level.rootT] in lin3w48_c_y01h_level.rootT in let b:=eval pattern lin3w48_c_y01g_num.rootT,lin3w48_c_y01g_num.leanT,lin3w48_c_y01g_num.emptyT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_rootT q_w48_c_y01g_num_leanT q_w48_c_y01g_num_emptyT) in exact r end).
Lemma q_w48_c_y01h_level_rootT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : q_w48_c_y01h_level_rootT N r=lin3w48_c_y01h_level.rootT N r.
Proof. unfold q_w48_c_y01h_level_rootT,lin3w48_c_y01h_level.rootT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_rootT_ok,?q_w48_c_y01g_num_leanT_ok,?q_w48_c_y01g_num_emptyT_ok). Qed.
Definition q_w48_c_y01h_level_rootsT := ltac:(let b:=eval cbv delta [lin3w48_c_y01h_level.rootsT] in lin3w48_c_y01h_level.rootsT in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3w48_c_y01h_level.rootT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_w48_c_y01h_level_rootT) in exact r end).
Lemma q_w48_c_y01h_level_rootsT_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : q_w48_c_y01h_level_rootsT N r=lin3w48_c_y01h_level.rootsT N r.
Proof. unfold q_w48_c_y01h_level_rootsT,lin3w48_c_y01h_level.rootsT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_w48_c_y01h_level_rootT_ok). Qed.
Definition q_w48_linefast_tightE := ltac:(let b:=eval cbv delta [lin3w48_linefast.tightE] in lin3w48_linefast.tightE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_fast.gUe,lin3w48_pow.mulD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_fast_gUe mulDq) in exact r end).
Lemma q_w48_linefast_tightE_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_w48_linefast_tightE e U I X=lin3w48_linefast.tightE e U I X.
Proof. unfold q_w48_linefast_tightE,lin3w48_linefast.tightE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_fast_gUe_ok,?mulDq_ok). Qed.
Definition q_w48_linefast_cornE := ltac:(let b:=eval cbv delta [lin3w48_linefast.cornE] in lin3w48_linefast.cornE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_pow.powU,lin3w48_fast.gUe,lin3w48_pow.mulD in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G mulUq powUq q_w48_fast_gUe mulDq) in exact r end).
Lemma q_w48_linefast_cornE_ok (j : nat) (e e2 : lin3w48_fast.ent) (U I X : BinNums.Z) : q_w48_linefast_cornE j e e2 U I X=lin3w48_linefast.cornE j e e2 U I X.
Proof. unfold q_w48_linefast_cornE,lin3w48_linefast.cornE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?powUq_ok,?q_w48_fast_gUe_ok,?mulDq_ok). Qed.
Definition q_w48_linefast_highLE := ltac:(let b:=eval cbv delta [lin3w48_linefast.highLE] in lin3w48_linefast.highLE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_pow.mulD,lin3w48_fast.gDe in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq mulDq q_w48_fast_gDe) in exact r end).
Lemma q_w48_linefast_highLE_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_w48_linefast_highLE e U I X=lin3w48_linefast.highLE e U I X.
Proof. unfold q_w48_linefast_highLE,lin3w48_linefast.highLE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?mulDq_ok,?q_w48_fast_gDe_ok). Qed.
Definition q_w48_linefast_zeroLE := ltac:(let b:=eval cbv delta [lin3w48_linefast.zeroLE] in lin3w48_linefast.zeroLE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3w48_pow.mulD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq zpUq mulDq) in exact r end).
Lemma q_w48_linefast_zeroLE_ok (e : lin3w48_fast.ent) (U X : BinNums.Z) : q_w48_linefast_zeroLE e U X=lin3w48_linefast.zeroLE e U X.
Proof. unfold q_w48_linefast_zeroLE,lin3w48_linefast.zeroLE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok,?mulDq_ok). Qed.
Definition q_w48_linefast_cutF := ltac:(let b:=eval cbv delta [lin3w48_linefast.cutF] in lin3w48_linefast.cutF in let b:=eval pattern lin3w48_linefast.highLE,lin3w48_linefast.zeroLE in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_linefast_highLE q_w48_linefast_zeroLE) in exact r end).
Lemma q_w48_linefast_cutF_ok (X : BinNums.Z) (e : lin3w48_fast.ent) (u mu : BinNums.Z) : q_w48_linefast_cutF X e u mu=lin3w48_linefast.cutF X e u mu.
Proof. unfold q_w48_linefast_cutF,lin3w48_linefast.cutF. cbv zeta. eqs ltac:(rewrite ?q_w48_linefast_highLE_ok,?q_w48_linefast_zeroLE_ok). Qed.
Definition q_w48_linefast_numsF := ltac:(let b:=eval cbv delta [lin3w48_linefast.numsF] in lin3w48_linefast.numsF in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.getE,lin3w48_linefast.tightE,lin3w48_linefast.cornE,lin3w48_linefast.cutF in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_w48_linefast_tightE q_w48_linefast_cornE q_w48_linefast_cutF) in exact r end).
Lemma q_w48_linefast_numsF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) : q_w48_linefast_numsF ka M c X m hx qx D=lin3w48_linefast.numsF ka M c X m hx qx D.
Proof. unfold q_w48_linefast_numsF,lin3w48_linefast.numsF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_getE_ok,?q_w48_linefast_tightE_ok,?q_w48_linefast_cornE_ok,?q_w48_linefast_cutF_ok). Qed.
Definition q_w48_linefast_rowsF := ltac:(let b:=eval cbv delta [lin3w48_linefast.rowsF] in lin3w48_linefast.rowsF in let b:=eval pattern lin3w48_linefast.numsF in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_linefast_numsF) in exact r end).
Lemma q_w48_linefast_rowsF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : q_w48_linefast_rowsF ka M c X m hx qx D C Q=lin3w48_linefast.rowsF ka M c X m hx qx D C Q.
Proof. unfold q_w48_linefast_rowsF,lin3w48_linefast.rowsF. cbv zeta. eqs ltac:(rewrite ?q_w48_linefast_numsF_ok). Qed.
Definition q_w48_linefast_tableF := ltac:(let b:=eval cbv delta [lin3w48_linefast.tableF] in lin3w48_linefast.tableF in let b:=eval pattern lin3w48_linefast.rowsF in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_linefast_rowsF) in exact r end).
Lemma q_w48_linefast_tableF_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : q_w48_linefast_tableF N r=lin3w48_linefast.tableF N r.
Proof. unfold q_w48_linefast_tableF,lin3w48_linefast.tableF. cbv zeta. eqs ltac:(rewrite ?q_w48_linefast_rowsF_ok). Qed.
Definition q_xd3_level_liftAllF := ltac:(let b:=eval cbv delta [lin3xd3_level.liftAllF] in lin3xd3_level.liftAllF in let b:=eval pattern lin3xd3_level.bandT,lin3w48_c_y01h_level.rootsT,lin3w48_linefast.tableF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xd3_level_bandT q_w48_c_y01h_level_rootsT q_w48_linefast_tableF) in exact r end).
Lemma q_xd3_level_liftAllF_ok (N : nat) (r : lin3w48_c_y01h_level.LineLevel) : q_xd3_level_liftAllF N r=lin3xd3_level.liftAllF N r.
Proof. unfold q_xd3_level_liftAllF,lin3xd3_level.liftAllF. cbv zeta. eqs ltac:(rewrite ?q_xd3_level_bandT_ok,?q_w48_c_y01h_level_rootsT_ok,?q_w48_linefast_tableF_ok). Qed.
