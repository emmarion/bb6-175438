(* lin3ya0_z_xg8_more: lin3xg8_more, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop.
From L3 Require lin3e27_geo.
From L3 Require lin3e83_law.
From L3 Require lin3ex4_reg lin3ya0_z_ex4_reg.
From L3 Require lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3ex6u_fast lin3ya0_z_ex6u_fast.
From L3 Require lin3i04_start.
From L3 Require lin3i20_start.
From L3 Require lin3w08_pow.
From L3 Require lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests.
From L3 Require lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts.
From L3 Require lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast.
From L3 Require lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3w48_c_y01h_level.
From L3 Require lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3w48_linefast.
From L3 Require lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require lin3x43_level.
From L3 Require lin3xd3_level.
From L3 Require lin3xd7_reg lin3ya0_z_xd7_reg.
From L3 Require lin3xd9_reg lin3ya0_z_xd9_reg.
From L3 Require lin3xe1_wire.
From L3 Require lin3xe4_kid lin3ya0_z_xe4_kid.
From L3 Require lin3xe4_miss lin3ya0_z_xe4_miss.
From L3 Require lin3xe5_level lin3ya0_z_xe5_level.
From L3 Require lin3xe5_num lin3ya0_z_xe5_num.
From L3 Require lin3xf2_num lin3ya0_z_xf2_num.
From L3 Require lin3xf4_cap lin3ya0_z_xf4_cap.
From L3 Require lin3xf4_level lin3ya0_z_xf4_level.
From L3 Require lin3xf4_num lin3ya0_z_xf4_num.
From L3 Require lin3xg0_reg lin3ya0_z_xg0_reg.
From L3 Require lin3xg3_level lin3ya0_z_xg3_level.
From L3 Require lin3xg3_num lin3ya0_z_xg3_num.
From L3 Require lin3xg3_root lin3ya0_z_xg3_root.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap lin3ya0_z_y03_gap.
From L3 Require lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3y03_num lin3ya0_z_y03_num.
From L3 Require lin3y04_switch.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_line lin3ya0_z_xg8_line.
From L3 Require Import lin3xg8_pow lin3ya0_z_xg8_pow.
From L3 Require Import lin3xg8_reg lin3ya0_z_xg8_reg.
From L3 Require Import lin3xg8_tac.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xg8_more.
Local Open Scope Z_scope.
Definition q_xg3_root_underL {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg3_root.underL] in lin3ya0_z_xg3_root.underL in let b:=eval pattern lin3ya0_z_w48_c_y01g_num.underRT in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underRT) in exact r end).
Lemma q_xg3_root_underL_ok {wdt:lin3ya0_width.Width} (k : nat) (a : BinNums.Z) : q_xg3_root_underL k a=lin3ya0_z_xg3_root.underL k a.
Proof. unfold q_xg3_root_underL,lin3ya0_z_xg3_root.underL. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_c_y01g_num_underRT @q_w48_c_y01g_num_underRT_ok). Qed.
Definition q_xg3_root_leanT99 {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg3_root.leanT99] in lin3ya0_z_xg3_root.leanT99 in let b:=eval pattern lin3ya0_z_w48_c_y01g_num.beforeT,lin3ya0_z_w48_c_y01g_num.baseU,lin3ya0_z_w48_c_y01g_num.pairD,lin3ya0_z_xg3_root.underL in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_beforeT q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD q_xg3_root_underL) in exact r end).
Lemma q_xg3_root_leanT99_ok {wdt:lin3ya0_width.Width} (k : nat) (a : BinNums.Z) : q_xg3_root_leanT99 k a=lin3ya0_z_xg3_root.leanT99 k a.
Proof. unfold q_xg3_root_leanT99,lin3ya0_z_xg3_root.leanT99. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_c_y01g_num_beforeT @q_w48_c_y01g_num_beforeT_ok;lin3ya0_width.swap @q_w48_c_y01g_num_baseU @q_w48_c_y01g_num_baseU_ok;lin3ya0_width.swap @q_w48_c_y01g_num_pairD @q_w48_c_y01g_num_pairD_ok;lin3ya0_width.swap @q_xg3_root_underL @q_xg3_root_underL_ok). Qed.
Definition q_xg3_level_rootS {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg3_level.rootS] in lin3ya0_z_xg3_level.rootS in let b:=eval pattern lin3ya0_z_xe5_level.rootT32,lin3ya0_z_xg3_root.leanT99 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_level_rootT32 q_xg3_root_leanT99) in exact r end).
Lemma q_xg3_level_rootS_ok {wdt:lin3ya0_width.Width} (N : nat) (r : lin3ex6u_base.LineLevel) : q_xg3_level_rootS N r=lin3ya0_z_xg3_level.rootS N r.
Proof. unfold q_xg3_level_rootS,lin3ya0_z_xg3_level.rootS. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xe5_level_rootT32 @q_xe5_level_rootT32_ok;lin3ya0_width.swap @q_xg3_root_leanT99 @q_xg3_root_leanT99_ok). Qed.
Definition q_xg3_level_rootsS {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg3_level.rootsS] in lin3ya0_z_xg3_level.rootsS in let b:=eval pattern lin3ya0_z_w48_c_y01g_num.turnT,lin3ya0_z_w48_c_y01g_num.zeroT0,lin3ya0_z_xg3_level.rootS in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_xg3_level_rootS) in exact r end).
Lemma q_xg3_level_rootsS_ok {wdt:lin3ya0_width.Width} (N : nat) (r : lin3ex6u_base.LineLevel) : q_xg3_level_rootsS N r=lin3ya0_z_xg3_level.rootsS N r.
Proof. unfold q_xg3_level_rootsS,lin3ya0_z_xg3_level.rootsS. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_c_y01g_num_turnT @q_w48_c_y01g_num_turnT_ok;lin3ya0_width.swap @q_w48_c_y01g_num_zeroT0 @q_w48_c_y01g_num_zeroT0_ok;lin3ya0_width.swap @q_xg3_level_rootS @q_xg3_level_rootS_ok). Qed.
Definition q_xg3_num_topF3 {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg3_num.topF3] in lin3ya0_z_xg3_num.topF3 in let b:=eval pattern lin3ya0_z_ex6u_fast.tightE in b in match b with ?G _ => let r:=eval cbv beta in (G q_ex6u_fast_tightE) in exact r end).
Lemma q_xg3_num_topF3_ok {wdt:lin3ya0_width.Width} (X : BinNums.Z) (D : list BinNums.Z) (e : lin3w48_fast.ent) : q_xg3_num_topF3 X D e=lin3ya0_z_xg3_num.topF3 X D e.
Proof. unfold q_xg3_num_topF3,lin3ya0_z_xg3_num.topF3. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_ex6u_fast_tightE @q_ex6u_fast_tightE_ok). Qed.
Definition q_xg3_num_numsF3 {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg3_num.numsF3] in lin3ya0_z_xg3_num.numsF3 in let b:=eval pattern lin3ya0_z_w48_fast.table,lin3ya0_z_w48_fast.getE,lin3ya0_z_ex6u_fast.tightE,lin3ya0_z_xg3_num.topF3,lin3ya0_z_ex6u_fast.cornE,lin3ya0_z_xe5_num.cutF1 in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_ex6u_fast_tightE q_xg3_num_topF3 q_ex6u_fast_cornE q_xe5_num_cutF1) in exact r end).
Lemma q_xg3_num_numsF3_ok {wdt:lin3ya0_width.Width} (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) : q_xg3_num_numsF3 ka M c X m hx qx D=lin3ya0_z_xg3_num.numsF3 ka M c X m hx qx D.
Proof. unfold q_xg3_num_numsF3,lin3ya0_z_xg3_num.numsF3. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_fast_table @q_w48_fast_table_ok;lin3ya0_width.swap @q_w48_fast_getE @q_w48_fast_getE_ok;lin3ya0_width.swap @q_ex6u_fast_tightE @q_ex6u_fast_tightE_ok;lin3ya0_width.swap @q_xg3_num_topF3 @q_xg3_num_topF3_ok;lin3ya0_width.swap @q_ex6u_fast_cornE @q_ex6u_fast_cornE_ok;lin3ya0_width.swap @q_xe5_num_cutF1 @q_xe5_num_cutF1_ok). Qed.
Definition q_xg3_num_rowsMF3 {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg3_num.rowsMF3] in lin3ya0_z_xg3_num.rowsMF3 in let b:=eval pattern lin3ya0_z_xg3_num.numsF3 in b in match b with ?G _ => let r:=eval cbv beta in (G q_xg3_num_numsF3) in exact r end).
Lemma q_xg3_num_rowsMF3_ok {wdt:lin3ya0_width.Width} (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : q_xg3_num_rowsMF3 ka M c X m hx qx D C Q=lin3ya0_z_xg3_num.rowsMF3 ka M c X m hx qx D C Q.
Proof. unfold q_xg3_num_rowsMF3,lin3ya0_z_xg3_num.rowsMF3. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xg3_num_numsF3 @q_xg3_num_numsF3_ok). Qed.
Definition q_xg3_level_baseSF {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg3_level.baseSF] in lin3ya0_z_xg3_level.baseSF in let b:=eval pattern lin3ya0_z_xg3_level.rootsS,lin3ya0_z_xg3_num.rowsMF3 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xg3_level_rootsS q_xg3_num_rowsMF3) in exact r end).
Lemma q_xg3_level_baseSF_ok {wdt:lin3ya0_width.Width} (N : nat) (r : lin3ex6u_base.LineLevel) : q_xg3_level_baseSF N r=lin3ya0_z_xg3_level.baseSF N r.
Proof. unfold q_xg3_level_baseSF,lin3ya0_z_xg3_level.baseSF. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xg3_level_rootsS @q_xg3_level_rootsS_ok;lin3ya0_width.swap @q_xg3_num_rowsMF3 @q_xg3_num_rowsMF3_ok). Qed.
Definition q_xg3_level_switchT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg3_level.switchT] in lin3ya0_z_xg3_level.switchT in let b:=eval pattern lin3ya0_z_w48_c_y01g_num.underT,lin3ya0_z_w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_xg3_level_switchT_ok {wdt:lin3ya0_width.Width} (k : nat) (Q : BinNums.Z) : q_xg3_level_switchT k Q=lin3ya0_z_xg3_level.switchT k Q.
Proof. unfold q_xg3_level_switchT,lin3ya0_z_xg3_level.switchT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_c_y01g_num_underT @q_w48_c_y01g_num_underT_ok;lin3ya0_width.swap @q_w48_c_y01g_num_overT @q_w48_c_y01g_num_overT_ok). Qed.
Definition q_xg3_level_lineSF {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg3_level.lineSF] in lin3ya0_z_xg3_level.lineSF in let b:=eval pattern lin3ya0_z_ex6u_base.stopT,lin3ya0_z_xg3_level.baseSF,lin3ya0_z_w48_c_y01g_num.fourT,lin3ya0_z_w48_c_y01g_num.liftT,lin3ya0_z_xg3_level.switchT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_xg3_level_baseSF q_w48_c_y01g_num_fourT q_w48_c_y01g_num_liftT q_xg3_level_switchT) in exact r end).
Lemma q_xg3_level_lineSF_ok {wdt:lin3ya0_width.Width} (N : nat) (r : lin3ex6u_base.LineLevel) : q_xg3_level_lineSF N r=lin3ya0_z_xg3_level.lineSF N r.
Proof. unfold q_xg3_level_lineSF,lin3ya0_z_xg3_level.lineSF. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_ex6u_base_stopT @q_ex6u_base_stopT_ok;lin3ya0_width.swap @q_xg3_level_baseSF @q_xg3_level_baseSF_ok;lin3ya0_width.swap @q_w48_c_y01g_num_fourT @q_w48_c_y01g_num_fourT_ok;lin3ya0_width.swap @q_w48_c_y01g_num_liftT @q_w48_c_y01g_num_liftT_ok;lin3ya0_width.swap @q_xg3_level_switchT @q_xg3_level_switchT_ok). Qed.
Definition q_xe4_miss_fineP {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe4_miss.fineP] in lin3ya0_z_xe4_miss.fineP in let b:=eval pattern lin3ya0_z_y03_num.pairU,lin3ya0_z_y03_num.powD2 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_pairU q_y03_num_powD2) in exact r end).
Lemma q_xe4_miss_fineP_ok {wdt:lin3ya0_width.Width} (k : nat) (C L a f : BinNums.Z) : q_xe4_miss_fineP k C L a f=lin3ya0_z_xe4_miss.fineP k C L a f.
Proof. unfold q_xe4_miss_fineP,lin3ya0_z_xe4_miss.fineP. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_pairU @q_y03_num_pairU_ok;lin3ya0_width.swap @q_y03_num_powD2 @q_y03_num_powD2_ok). Qed.
Definition q_xe4_miss_missT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe4_miss.missT] in lin3ya0_z_xe4_miss.missT in let b:=eval pattern lin3ya0_z_y03_num.limitP,lin3ya0_z_y03_num.aboveP,lin3ya0_z_y03_num.underP,lin3ya0_z_xe4_miss.fineP in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_limitP q_y03_num_aboveP q_y03_num_underP q_xe4_miss_fineP) in exact r end).
Lemma q_xe4_miss_missT_ok {wdt:lin3ya0_width.Width} (k : nat) (C : BinNums.Z) : q_xe4_miss_missT k C=lin3ya0_z_xe4_miss.missT k C.
Proof. unfold q_xe4_miss_missT,lin3ya0_z_xe4_miss.missT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_limitP @q_y03_num_limitP_ok;lin3ya0_width.swap @q_y03_num_aboveP @q_y03_num_aboveP_ok;lin3ya0_width.swap @q_y03_num_underP @q_y03_num_underP_ok;lin3ya0_width.swap @q_xe4_miss_fineP @q_xe4_miss_fineP_ok). Qed.
Definition q_xe4_kid_commonM {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe4_kid.commonM] in lin3ya0_z_xe4_kid.commonM in let b:=eval pattern lin3ya0_z_y03_num.stopT,lin3ya0_z_xe4_miss.missT,lin3ya0_z_y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xe4_miss_missT q_y03_level_rowsT) in exact r end).
Lemma q_xe4_kid_commonM_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xe4_kid_commonM n0 z r=lin3ya0_z_xe4_kid.commonM n0 z r.
Proof. unfold q_xe4_kid_commonM,lin3ya0_z_xe4_kid.commonM. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_stopT @q_y03_num_stopT_ok;lin3ya0_width.swap @q_xe4_miss_missT @q_xe4_miss_missT_ok;lin3ya0_width.swap @q_y03_level_rowsT @q_y03_level_rowsT_ok). Qed.
Definition q_xe4_kid_kidM {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe4_kid.kidM] in lin3ya0_z_xe4_kid.kidM in let b:=eval pattern lin3ya0_z_xe4_kid.commonM,lin3ya0_z_y03_gap.ogapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe4_kid_commonM q_y03_gap_ogapT) in exact r end).
Lemma q_xe4_kid_kidM_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xe4_kid_kidM n0 z r=lin3ya0_z_xe4_kid.kidM n0 z r.
Proof. unfold q_xe4_kid_kidM,lin3ya0_z_xe4_kid.kidM. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xe4_kid_commonM @q_xe4_kid_commonM_ok;lin3ya0_width.swap @q_y03_gap_ogapT @q_y03_gap_ogapT_ok). Qed.
Definition q_xd9_reg_mergeT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xd9_reg.mergeT] in lin3ya0_z_xd9_reg.mergeT in let b:=eval pattern lin3ya0_z_y03_num.leT,lin3ya0_z_y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_geT) in exact r end).
Lemma q_xd9_reg_mergeT_ok {wdt:lin3ya0_width.Width} (k : nat) (Q : BinNums.Z) : q_xd9_reg_mergeT k Q=lin3ya0_z_xd9_reg.mergeT k Q.
Proof. unfold q_xd9_reg_mergeT,lin3ya0_z_xd9_reg.mergeT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_leT @q_y03_num_leT_ok;lin3ya0_width.swap @q_y03_num_geT @q_y03_num_geT_ok). Qed.
Definition q_xd9_reg_commonM {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xd9_reg.commonM] in lin3ya0_z_xd9_reg.commonM in let b:=eval pattern lin3ya0_z_xd9_reg.mergeT,lin3ya0_z_y03_num.rootT,lin3ya0_z_y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xd9_reg_mergeT q_y03_num_rootT q_y03_level_rowsT) in exact r end).
Lemma q_xd9_reg_commonM_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xd9_reg_commonM n0 z r=lin3ya0_z_xd9_reg.commonM n0 z r.
Proof. unfold q_xd9_reg_commonM,lin3ya0_z_xd9_reg.commonM. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xd9_reg_mergeT @q_xd9_reg_mergeT_ok;lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_y03_level_rowsT @q_y03_level_rowsT_ok). Qed.
Definition q_xd9_reg_prodM {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xd9_reg.prodM] in lin3ya0_z_xd9_reg.prodM in let b:=eval pattern lin3ya0_z_xd9_reg.commonM,lin3ya0_z_ex4_reg.dateK in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xd9_reg_commonM q_ex4_reg_dateK) in exact r end).
Lemma q_xd9_reg_prodM_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xd9_reg_prodM n0 z r=lin3ya0_z_xd9_reg.prodM n0 z r.
Proof. unfold q_xd9_reg_prodM,lin3ya0_z_xd9_reg.prodM. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xd9_reg_commonM @q_xd9_reg_commonM_ok;lin3ya0_width.swap @q_ex4_reg_dateK @q_ex4_reg_dateK_ok). Qed.
Definition q_xg0_reg_tightT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg0_reg.tightT] in lin3ya0_z_xg0_reg.tightT in let b:=eval pattern lin3ya0_z_y03_num.leT,lin3ya0_z_y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_geT) in exact r end).
Lemma q_xg0_reg_tightT_ok {wdt:lin3ya0_width.Width} (k : nat) (Q : BinNums.Z) : q_xg0_reg_tightT k Q=lin3ya0_z_xg0_reg.tightT k Q.
Proof. unfold q_xg0_reg_tightT,lin3ya0_z_xg0_reg.tightT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_leT @q_y03_num_leT_ok;lin3ya0_width.swap @q_y03_num_geT @q_y03_num_geT_ok). Qed.
Definition q_xg0_reg_roomT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg0_reg.roomT] in lin3ya0_z_xg0_reg.roomT in let b:=eval pattern lin3ya0_z_y03_num.leT,lin3ya0_z_y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_geT) in exact r end).
Lemma q_xg0_reg_roomT_ok {wdt:lin3ya0_width.Width} (k : nat) (Q : BinNums.Z) : q_xg0_reg_roomT k Q=lin3ya0_z_xg0_reg.roomT k Q.
Proof. unfold q_xg0_reg_roomT,lin3ya0_z_xg0_reg.roomT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_leT @q_y03_num_leT_ok;lin3ya0_width.swap @q_y03_num_geT @q_y03_num_geT_ok). Qed.
Definition q_xg0_reg_gapT4 {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg0_reg.gapT4] in lin3ya0_z_xg0_reg.gapT4 in let b:=eval pattern lin3ya0_z_xg0_reg.tightT,lin3ya0_z_xg0_reg.roomT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xg0_reg_tightT q_xg0_reg_roomT) in exact r end).
Lemma q_xg0_reg_gapT4_ok {wdt:lin3ya0_width.Width} (k : nat) (Q : BinNums.Z) : q_xg0_reg_gapT4 k Q=lin3ya0_z_xg0_reg.gapT4 k Q.
Proof. unfold q_xg0_reg_gapT4,lin3ya0_z_xg0_reg.gapT4. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xg0_reg_tightT @q_xg0_reg_tightT_ok;lin3ya0_width.swap @q_xg0_reg_roomT @q_xg0_reg_roomT_ok). Qed.
Definition q_xg0_reg_rowR {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg0_reg.rowR] in lin3ya0_z_xg0_reg.rowR in let b:=eval pattern lin3ya0_z_ex4_reg.dateK,lin3ya0_z_y03_level.rowsT,lin3ya0_z_xd7_reg.rowL in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex4_reg_dateK q_y03_level_rowsT q_xd7_reg_rowL) in exact r end).
Lemma q_xg0_reg_rowR_ok {wdt:lin3ya0_width.Width} (k z : nat) (r : lin3y03_level.RegLevel) : q_xg0_reg_rowR k z r=lin3ya0_z_xg0_reg.rowR k z r.
Proof. unfold q_xg0_reg_rowR,lin3ya0_z_xg0_reg.rowR. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_ex4_reg_dateK @q_ex4_reg_dateK_ok;lin3ya0_width.swap @q_y03_level_rowsT @q_y03_level_rowsT_ok;lin3ya0_width.swap @q_xd7_reg_rowL @q_xd7_reg_rowL_ok). Qed.
Definition q_xg0_reg_swT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xg0_reg.swT] in lin3ya0_z_xg0_reg.swT in let b:=eval pattern lin3ya0_z_xg0_reg.gapT4,lin3ya0_z_y03_num.rootT,lin3ya0_z_xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xg0_reg_gapT4 q_y03_num_rootT q_xg0_reg_rowR) in exact r end).
Lemma q_xg0_reg_swT_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xg0_reg_swT n0 z r=lin3ya0_z_xg0_reg.swT n0 z r.
Proof. unfold q_xg0_reg_swT,lin3ya0_z_xg0_reg.swT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xg0_reg_gapT4 @q_xg0_reg_gapT4_ok;lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xg0_reg_rowR @q_xg0_reg_rowR_ok). Qed.
Definition q_w48_c_w11_tests_topU {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w11_tests.topU] in lin3ya0_z_w48_c_w11_tests.topU in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.lxU in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_lxU) in exact r end).
Lemma q_w48_c_w11_tests_topU_ok {wdt:lin3ya0_width.Width} (j : nat) (X : BinNums.Z) : q_w48_c_w11_tests_topU j X=lin3ya0_z_w48_c_w11_tests.topU j X.
Proof. unfold q_w48_c_w11_tests_topU,lin3ya0_z_w48_c_w11_tests.topU. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_lxU @q_w48_c_w11_tests_lxU_ok). Qed.
Definition q_w48_c_w11_tests_gD {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w11_tests.gD] in lin3ya0_z_w48_c_w11_tests.gD in let b:=eval pattern lin3ya0_z_w48_pow.mulD,lin3w48_c_w11_tests.zpD,lin3ya0_z_w48_pow.lamD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulDq zpDq q_w48_pow_lamD) in exact r end).
Lemma q_w48_c_w11_tests_gD_ok {wdt:lin3ya0_width.Width} (j : nat) (U I : BinNums.Z) : q_w48_c_w11_tests_gD j U I=lin3ya0_z_w48_c_w11_tests.gD j U I.
Proof. unfold q_w48_c_w11_tests_gD,lin3ya0_z_w48_c_w11_tests.gD. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @zpDq @zpDq_ok;lin3ya0_width.swap @q_w48_pow_lamD @q_w48_pow_lamD_ok). Qed.
Definition q_w48_c_y01g_fast_highLZ {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_y01g_fast.highLZ] in lin3ya0_z_w48_c_y01g_fast.highLZ in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.topU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.gD,lin3ya0_z_w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_c_y01g_fast_highLZ_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_w48_c_y01g_fast_highLZ k j U I X=lin3ya0_z_w48_c_y01g_fast.highLZ k j U I X.
Proof. unfold q_w48_c_y01g_fast_highLZ,lin3ya0_z_w48_c_y01g_fast.highLZ. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topU @q_w48_c_w11_tests_topU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gD @q_w48_c_w11_tests_gD_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kL @q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_c_w11_tests_topD {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w11_tests.topD] in lin3ya0_z_w48_c_w11_tests.topD in let b:=eval pattern lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_pow.lamD in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulDq q_w48_pow_lamD) in exact r end).
Lemma q_w48_c_w11_tests_topD_ok {wdt:lin3ya0_width.Width} (j : nat) (X : BinNums.Z) : q_w48_c_w11_tests_topD j X=lin3ya0_z_w48_c_w11_tests.topD j X.
Proof. unfold q_w48_c_w11_tests_topD,lin3ya0_z_w48_c_w11_tests.topD. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_pow_lamD @q_w48_pow_lamD_ok). Qed.
Definition q_w48_c_y01g_fast_zeroLZ {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_y01g_fast.zeroLZ] in lin3ya0_z_w48_c_y01g_fast.zeroLZ in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3ya0_z_w48_c_w11_tests.lxU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_w48_c_w11_tests_lxU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_y01g_fast_zeroLZ_ok {wdt:lin3ya0_width.Width} (k j : nat) (U X : BinNums.Z) : q_w48_c_y01g_fast_zeroLZ k j U X=lin3ya0_z_w48_c_y01g_fast.zeroLZ k j U X.
Proof. unfold q_w48_c_y01g_fast_zeroLZ,lin3ya0_z_w48_c_y01g_fast.zeroLZ. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @zpUq @zpUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_lxU @q_w48_c_w11_tests_lxU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xe5_num_cutT1 {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe5_num.cutT1] in lin3ya0_z_xe5_num.cutT1 in let b:=eval pattern lin3ya0_z_w48_c_y01g_fast.highLZ,lin3ya0_z_w48_c_y01g_fast.zeroLZ in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_fast_highLZ q_w48_c_y01g_fast_zeroLZ) in exact r end).
Lemma q_xe5_num_cutT1_ok {wdt:lin3ya0_width.Width} (ka : nat) (X : BinNums.Z) (i : nat) (u mu : BinNums.Z) : q_xe5_num_cutT1 ka X i u mu=lin3ya0_z_xe5_num.cutT1 ka X i u mu.
Proof. unfold q_xe5_num_cutT1,lin3ya0_z_xe5_num.cutT1. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_c_y01g_fast_highLZ @q_w48_c_y01g_fast_highLZ_ok;lin3ya0_width.swap @q_w48_c_y01g_fast_zeroLZ @q_w48_c_y01g_fast_zeroLZ_ok). Qed.
Definition q_w48_c_w11_tests_gU {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w11_tests.gU] in lin3ya0_z_w48_c_w11_tests.gU in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3ya0_z_w48_c_w11_tests.lxU in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_w48_c_w11_tests_lxU) in exact r end).
Lemma q_w48_c_w11_tests_gU_ok {wdt:lin3ya0_width.Width} (j : nat) (U I : BinNums.Z) : q_w48_c_w11_tests_gU j U I=lin3ya0_z_w48_c_w11_tests.gU j U I.
Proof. unfold q_w48_c_w11_tests_gU,lin3ya0_z_w48_c_w11_tests.gU. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @zpUq @zpUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_lxU @q_w48_c_w11_tests_lxU_ok). Qed.
Definition q_xf4_cap_underGZ {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf4_cap.underGZ] in lin3ya0_z_xf4_cap.underGZ in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xf4_cap_underGZ_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_xf4_cap_underGZ k j U I X=lin3ya0_z_xf4_cap.underGZ k j U I X.
Proof. unfold q_xf4_cap_underGZ,lin3ya0_z_xf4_cap.underGZ. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gU @q_w48_c_w11_tests_gU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xf4_num_spentT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf4_num.spentT] in lin3ya0_z_xf4_num.spentT in let b:=eval pattern lin3ya0_z_xe5_num.cutT1,lin3ya0_z_xf4_cap.underGZ in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_num_cutT1 q_xf4_cap_underGZ) in exact r end).
Lemma q_xf4_num_spentT_ok {wdt:lin3ya0_width.Width} (ka : nat) (X u q mu : BinNums.Z) : q_xf4_num_spentT ka X u q mu=lin3ya0_z_xf4_num.spentT ka X u q mu.
Proof. unfold q_xf4_num_spentT,lin3ya0_z_xf4_num.spentT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xe5_num_cutT1 @q_xe5_num_cutT1_ok;lin3ya0_width.swap @q_xf4_cap_underGZ @q_xf4_cap_underGZ_ok). Qed.
Definition q_xf4_num_numsFU {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf4_num.numsFU] in lin3ya0_z_xf4_num.numsFU in let b:=eval pattern lin3ya0_z_w48_fast.table,lin3ya0_z_w48_fast.getE,lin3ya0_z_ex6u_fast.tightE,lin3ya0_z_ex6u_fast.cornE,lin3ya0_z_xf4_num.spentT,lin3ya0_z_xe5_num.cutF1 in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_ex6u_fast_tightE q_ex6u_fast_cornE q_xf4_num_spentT q_xe5_num_cutF1) in exact r end).
Lemma q_xf4_num_numsFU_ok {wdt:lin3ya0_width.Width} (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) : q_xf4_num_numsFU ka M c X m hx qx D=lin3ya0_z_xf4_num.numsFU ka M c X m hx qx D.
Proof. unfold q_xf4_num_numsFU,lin3ya0_z_xf4_num.numsFU. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_fast_table @q_w48_fast_table_ok;lin3ya0_width.swap @q_w48_fast_getE @q_w48_fast_getE_ok;lin3ya0_width.swap @q_ex6u_fast_tightE @q_ex6u_fast_tightE_ok;lin3ya0_width.swap @q_ex6u_fast_cornE @q_ex6u_fast_cornE_ok;lin3ya0_width.swap @q_xf4_num_spentT @q_xf4_num_spentT_ok;lin3ya0_width.swap @q_xe5_num_cutF1 @q_xe5_num_cutF1_ok). Qed.
Definition q_xf4_num_rowsFU {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf4_num.rowsFU] in lin3ya0_z_xf4_num.rowsFU in let b:=eval pattern lin3ya0_z_xf4_num.numsFU in b in match b with ?G _ => let r:=eval cbv beta in (G q_xf4_num_numsFU) in exact r end).
Lemma q_xf4_num_rowsFU_ok {wdt:lin3ya0_width.Width} (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : q_xf4_num_rowsFU ka M c X m hx qx D C Q=lin3ya0_z_xf4_num.rowsFU ka M c X m hx qx D C Q.
Proof. unfold q_xf4_num_rowsFU,lin3ya0_z_xf4_num.rowsFU. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xf4_num_numsFU @q_xf4_num_numsFU_ok). Qed.
Definition q_xf4_level_baseFU {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf4_level.baseFU] in lin3ya0_z_xf4_level.baseFU in let b:=eval pattern lin3ya0_z_xe5_level.rootsT32,lin3ya0_z_xf4_num.rowsFU in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_level_rootsT32 q_xf4_num_rowsFU) in exact r end).
Lemma q_xf4_level_baseFU_ok {wdt:lin3ya0_width.Width} (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf4_level_baseFU N r=lin3ya0_z_xf4_level.baseFU N r.
Proof. unfold q_xf4_level_baseFU,lin3ya0_z_xf4_level.baseFU. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xe5_level_rootsT32 @q_xe5_level_rootsT32_ok;lin3ya0_width.swap @q_xf4_num_rowsFU @q_xf4_num_rowsFU_ok). Qed.
Definition q_xf4_level_lineLowF {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf4_level.lineLowF] in lin3ya0_z_xf4_level.lineLowF in let b:=eval pattern lin3ya0_z_w48_c_y01g_num.fourT,lin3ya0_z_xf4_level.baseFU in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fourT q_xf4_level_baseFU) in exact r end).
Lemma q_xf4_level_lineLowF_ok {wdt:lin3ya0_width.Width} (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf4_level_lineLowF N r=lin3ya0_z_xf4_level.lineLowF N r.
Proof. unfold q_xf4_level_lineLowF,lin3ya0_z_xf4_level.lineLowF. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_c_y01g_num_fourT @q_w48_c_y01g_num_fourT_ok;lin3ya0_width.swap @q_xf4_level_baseFU @q_xf4_level_baseFU_ok). Qed.
