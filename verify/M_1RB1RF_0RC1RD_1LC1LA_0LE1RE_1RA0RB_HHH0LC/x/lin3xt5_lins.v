(* lin3xt5_lins (written by work/lin3xt5/gen.py, from genfast.py): fast copies of the checkers lin3xh0_line.lineAny, lin3xi3_level.collSF, lin3xj2_wide.leanLineF.
   n_MODULE_NAME = the definition of lin3MODULE.NAME with the row tests of lin3xt5_base / lin3xt5_line and the products of lin3xg8_pow; n_.._ok: it is EQUAL to the old one for all arguments.  21 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex6u_base.
From L3 Require lin3ex6u_fast.
From L3 Require lin3ex6u_level.
From L3 Require lin3exe_level.
From L3 Require lin3exe_one.
From L3 Require lin3exe_zero.
From L3 Require lin3exeb_level.
From L3 Require lin3exeb_short.
From L3 Require lin3w48_c_y01g_num.
From L3 Require lin3w48_fast.
From L3 Require lin3xe1_wire.
From L3 Require lin3xe5_level.
From L3 Require lin3xf2_num.
From L3 Require lin3xf3_level.
From L3 Require lin3xf3_olevel.
From L3 Require lin3xf3_qlevel.
From L3 Require lin3xf4_level.
From L3 Require lin3xg2_branch.
From L3 Require lin3xg2_dates.
From L3 Require lin3xg2_level.
From L3 Require lin3xg2_num.
From L3 Require lin3xg2_wide.
From L3 Require lin3xg3_level.
From L3 Require lin3xg8_line.
From L3 Require lin3xh0_line.
From L3 Require lin3xh4_pass.
From L3 Require lin3xh4_wide.
From L3 Require lin3xj2_fast.
From L3 Require lin3xj2_pass.
From L3 Require lin3xj2_wide.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_line.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xh0_fastgen.
From L3 Require Import lin3xt5_line.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition n_ex6u_fast_rowsF := ltac:(let b:=eval cbv delta [lin3ex6u_fast.rowsF] in lin3ex6u_fast.rowsF in let b:=eval pattern lin3ex6u_fast.numsF in b in match b with ?G _ => let r:=eval cbv beta in (G numsN) in exact r end).
Lemma n_ex6u_fast_rowsF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : n_ex6u_fast_rowsF ka M c X m hx qx D C Q=lin3ex6u_fast.rowsF ka M c X m hx qx D C Q.
Proof. unfold n_ex6u_fast_rowsF,lin3ex6u_fast.rowsF. cbv zeta. eqs ltac:(rewrite ?numsN_ok). Qed.
Definition n_ex6u_fast_tableF := ltac:(let b:=eval cbv delta [lin3ex6u_fast.tableF] in lin3ex6u_fast.tableF in let b:=eval pattern lin3ex6u_fast.rowsF in b in match b with ?G _ => let r:=eval cbv beta in (G n_ex6u_fast_rowsF) in exact r end).
Lemma n_ex6u_fast_tableF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_ex6u_fast_tableF N r=lin3ex6u_fast.tableF N r.
Proof. unfold n_ex6u_fast_tableF,lin3ex6u_fast.tableF. cbv zeta. eqs ltac:(rewrite ?n_ex6u_fast_rowsF_ok). Qed.
Definition n_exeb_level_liftAllF := ltac:(let b:=eval cbv delta [lin3exeb_level.liftAllF] in lin3exeb_level.liftAllF in let b:=eval pattern lin3exeb_level.bandT,lin3ex6u_level.rootsT,lin3ex6u_fast.tableF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_exeb_level_bandT q_ex6u_level_rootsT n_ex6u_fast_tableF) in exact r end).
Lemma n_exeb_level_liftAllF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_exeb_level_liftAllF N r=lin3exeb_level.liftAllF N r.
Proof. unfold n_exeb_level_liftAllF,lin3exeb_level.liftAllF. cbv zeta. eqs ltac:(rewrite ?q_exeb_level_bandT_ok,?q_ex6u_level_rootsT_ok,?n_ex6u_fast_tableF_ok). Qed.
Definition n_exe_zero_liftZeroF := ltac:(let b:=eval cbv delta [lin3exe_zero.liftZeroF] in lin3exe_zero.liftZeroF in let b:=eval pattern lin3ex6u_base.stopT,lin3exe_zero.rootsZ,lin3ex6u_fast.tableF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_exe_zero_rootsZ n_ex6u_fast_tableF) in exact r end).
Lemma n_exe_zero_liftZeroF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_exe_zero_liftZeroF N r=lin3exe_zero.liftZeroF N r.
Proof. unfold n_exe_zero_liftZeroF,lin3exe_zero.liftZeroF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_exe_zero_rootsZ_ok,?n_ex6u_fast_tableF_ok). Qed.
Definition n_ex6u_level_baseF := ltac:(let b:=eval cbv delta [lin3ex6u_level.baseF] in lin3ex6u_level.baseF in let b:=eval pattern lin3ex6u_level.rootsT,lin3ex6u_fast.tableF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_level_rootsT n_ex6u_fast_tableF) in exact r end).
Lemma n_ex6u_level_baseF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_ex6u_level_baseF N r=lin3ex6u_level.baseF N r.
Proof. unfold n_ex6u_level_baseF,lin3ex6u_level.baseF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_level_rootsT_ok,?n_ex6u_fast_tableF_ok). Qed.
Definition n_exe_one_lineOneT := ltac:(let b:=eval cbv delta [lin3exe_one.lineOneT] in lin3exe_one.lineOneT in let b:=eval pattern lin3exe_one.oneWideT,lin3ex6u_level.baseF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_exe_one_oneWideT n_ex6u_level_baseF) in exact r end).
Lemma n_exe_one_lineOneT_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_exe_one_lineOneT N r=lin3exe_one.lineOneT N r.
Proof. unfold n_exe_one_lineOneT,lin3exe_one.lineOneT. cbv zeta. eqs ltac:(rewrite ?q_exe_one_oneWideT_ok,?n_ex6u_level_baseF_ok). Qed.
Definition n_exeb_short_shortLineF := ltac:(let b:=eval cbv delta [lin3exeb_short.shortLineF] in lin3exeb_short.shortLineF in let b:=eval pattern lin3w48_c_y01g_num.fullT,lin3exeb_short.shortBase,lin3ex6u_fast.rowsF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fullT q_exeb_short_shortBase n_ex6u_fast_rowsF) in exact r end).
Lemma n_exeb_short_shortLineF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_exeb_short_shortLineF N r=lin3exeb_short.shortLineF N r.
Proof. unfold n_exeb_short_shortLineF,lin3exeb_short.shortLineF. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_fullT_ok,?q_exeb_short_shortBase_ok,?n_ex6u_fast_rowsF_ok). Qed.
Definition n_xf3_olevel_tableOF := ltac:(let b:=eval cbv delta [lin3xf3_olevel.tableOF] in lin3xf3_olevel.tableOF in let b:=eval pattern lin3ex6u_fast.rowsF in b in match b with ?G _ => let r:=eval cbv beta in (G n_ex6u_fast_rowsF) in exact r end).
Lemma n_xf3_olevel_tableOF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_xf3_olevel_tableOF N r=lin3xf3_olevel.tableOF N r.
Proof. unfold n_xf3_olevel_tableOF,lin3xf3_olevel.tableOF. cbv zeta. eqs ltac:(rewrite ?n_ex6u_fast_rowsF_ok). Qed.
Definition n_xf3_olevel_lowLineF := ltac:(let b:=eval cbv delta [lin3xf3_olevel.lowLineF] in lin3xf3_olevel.lowLineF in let b:=eval pattern lin3ex6u_base.stopT,lin3xf3_olevel.headO,lin3xf3_olevel.tableOF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_xf3_olevel_headO n_xf3_olevel_tableOF) in exact r end).
Lemma n_xf3_olevel_lowLineF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_xf3_olevel_lowLineF N r=lin3xf3_olevel.lowLineF N r.
Proof. unfold n_xf3_olevel_lowLineF,lin3xf3_olevel.lowLineF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_xf3_olevel_headO_ok,?n_xf3_olevel_tableOF_ok). Qed.
Definition n_xf3_qlevel_tableOF := ltac:(let b:=eval cbv delta [lin3xf3_qlevel.tableOF] in lin3xf3_qlevel.tableOF in let b:=eval pattern lin3ex6u_fast.rowsF in b in match b with ?G _ => let r:=eval cbv beta in (G n_ex6u_fast_rowsF) in exact r end).
Lemma n_xf3_qlevel_tableOF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_xf3_qlevel_tableOF N r=lin3xf3_qlevel.tableOF N r.
Proof. unfold n_xf3_qlevel_tableOF,lin3xf3_qlevel.tableOF. cbv zeta. eqs ltac:(rewrite ?n_ex6u_fast_rowsF_ok). Qed.
Definition n_xf3_qlevel_lowOneF := ltac:(let b:=eval cbv delta [lin3xf3_qlevel.lowOneF] in lin3xf3_qlevel.lowOneF in let b:=eval pattern lin3ex6u_base.stopT,lin3xf3_qlevel.headO,lin3xf3_qlevel.tableOF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_xf3_qlevel_headO n_xf3_qlevel_tableOF) in exact r end).
Lemma n_xf3_qlevel_lowOneF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_xf3_qlevel_lowOneF N r=lin3xf3_qlevel.lowOneF N r.
Proof. unfold n_xf3_qlevel_lowOneF,lin3xf3_qlevel.lowOneF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_xf3_qlevel_headO_ok,?n_xf3_qlevel_tableOF_ok). Qed.
(* taken: inside the next copy *)
(* taken: inside the next copy *)
Definition n_xg2_dates_rowsDF := ltac:(let b:=eval cbv delta [lin3xg2_dates.rowsDF] in lin3xg2_dates.rowsDF in let b:=eval pattern lin3xg2_dates.numsDF in b in match b with ?G _ => let r:=eval cbv beta in (G numsDN) in exact r end).
Lemma n_xg2_dates_rowsDF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : n_xg2_dates_rowsDF ka M c X m hx qx D C Q=lin3xg2_dates.rowsDF ka M c X m hx qx D C Q.
Proof. unfold n_xg2_dates_rowsDF,lin3xg2_dates.rowsDF. cbv zeta. eqs ltac:(rewrite ?numsDN_ok). Qed.
Definition n_xh4_wide_shortLineF (N:nat) (r:lin3ex6u_base.LineLevel) : bool := match lin3ex6u_base.lS r with
 | lin3ex6u_base.MergeShort | lin3ex6u_base.MergeFull => if lin3xh4_pass.shortT2 (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then lin3xg8_line.q_xg2_level_baseG (lin3xg2_dates.onRow n_xg2_dates_rowsDF) lin3xg8_line.q_xe5_level_rootT32 N r else false | _ => false end.
Lemma n_xh4_wide_shortLineF_ok N r : n_xh4_wide_shortLineF N r=lin3xh4_wide.shortLineF N r.
Proof. unfold n_xh4_wide_shortLineF,lin3xh4_wide.shortLineF,lin3xh4_wide.shortG. rewrite (lin3xg8_line.q_xg2_level_baseG_ok _ (lin3xg2_dates.onRow lin3xg2_dates.rowsDF) _ lin3xe5_level.rootT32 (lin3xg8_line.onRow_ext _ _ n_xg2_dates_rowsDF_ok) lin3xg8_line.q_xe5_level_rootT32_ok). reflexivity. Qed.
Lemma onRow_ext rows rows' : (forall ka M c X m hx qx D C Q,rows ka M c X m hx qx D C Q=rows' ka M c X m hx qx D C Q) -> forall N r,lin3xg2_dates.onRow rows N r=lin3xg2_dates.onRow rows' N r.
Proof. intros H N r. unfold lin3xg2_dates.onRow. apply H. Qed.
Definition n_xg2_dates_lineDatesF := q_xg2_level_lineG (lin3xg2_dates.onRow n_xg2_dates_rowsDF) q_xe5_level_rootT32.
Lemma n_xg2_dates_lineDatesF_ok N r : n_xg2_dates_lineDatesF N r=lin3xg2_dates.lineDatesF N r.
Proof. unfold n_xg2_dates_lineDatesF,lin3xg2_dates.lineDatesF. apply q_xg2_level_lineG_ok;[apply onRow_ext;exact n_xg2_dates_rowsDF_ok|exact q_xe5_level_rootT32_ok]. Qed.
Definition n_xg2_wide_lineWideF := lin3xg2_branch.extG lin3xg2_wide.mergeSel (fun r=>r) q_xg2_wide_mergeB (lin3xg2_dates.onRow n_xg2_dates_rowsDF) n_xg2_dates_lineDatesF.
Lemma n_xg2_wide_lineWideF_ok N r : n_xg2_wide_lineWideF N r=lin3xg2_wide.lineWideF N r.
Proof. unfold n_xg2_wide_lineWideF,lin3xg2_wide.lineWideF,lin3xg2_branch.extG. rewrite q_xg2_wide_mergeB_ok,(onRow_ext _ _ n_xg2_dates_rowsDF_ok),n_xg2_dates_lineDatesF_ok. reflexivity. Qed.
Definition n_xh0_line_lineAny := ltac:(let b:=eval cbv delta [lin3xh0_line.lineAny] in lin3xh0_line.lineAny in let b:=eval pattern lin3exeb_level.liftAllF,lin3exe_zero.liftZeroF,lin3exe_one.lineOneT,lin3exeb_short.shortLineF,lin3xf3_level.crossLineF,lin3xf3_olevel.lowLineF,lin3xf3_qlevel.lowOneF,lin3xf4_level.lineLowF,lin3xh4_wide.shortLineF,lin3xg3_level.lineSF,lin3xg2_wide.lineWideF in b in match b with ?G _ _ _ _ _ _ _ _ _ _ _ => let r:=eval cbv beta in (G n_exeb_level_liftAllF n_exe_zero_liftZeroF n_exe_one_lineOneT n_exeb_short_shortLineF q_xf3_level_crossLineF n_xf3_olevel_lowLineF n_xf3_qlevel_lowOneF q_xf4_level_lineLowF n_xh4_wide_shortLineF q_xg3_level_lineSF n_xg2_wide_lineWideF) in exact r end).
Lemma n_xh0_line_lineAny_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_xh0_line_lineAny N r=lin3xh0_line.lineAny N r.
Proof. unfold n_xh0_line_lineAny,lin3xh0_line.lineAny. cbv zeta. eqs ltac:(rewrite ?n_exeb_level_liftAllF_ok,?n_exe_zero_liftZeroF_ok,?n_exe_one_lineOneT_ok,?n_exeb_short_shortLineF_ok,?q_xf3_level_crossLineF_ok,?n_xf3_olevel_lowLineF_ok,?n_xf3_qlevel_lowOneF_ok,?q_xf4_level_lineLowF_ok,?n_xh4_wide_shortLineF_ok,?q_xg3_level_lineSF_ok,?n_xg2_wide_lineWideF_ok). Qed.
(* taken: inside the next copy *)
(* taken: inside the next copy *)
Definition n_xj2_wide_leanLineF (N:nat) (r:lin3ex6u_base.LineLevel) : bool := match lin3ex6u_base.lS r with
 | lin3ex6u_base.CrossFour => if lin3xj2_fast.leanTestQ (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then lin3xg8_line.q_xg2_level_baseG (lin3xg2_dates.onRow n_xg2_dates_rowsDF) lin3xg8_line.q_xe5_level_rootT32 N (lin3xe1_wire.asPass r) else false | _ => false end.
Lemma n_xj2_wide_leanLineF_ok N r : n_xj2_wide_leanLineF N r=lin3xj2_wide.leanLineF N r.
Proof. unfold n_xj2_wide_leanLineF,lin3xj2_wide.leanLineF,lin3xj2_wide.fourLeanG. rewrite lin3xj2_fast.leanTestQ_ok,(lin3xg8_line.q_xg2_level_baseG_ok _ (lin3xg2_dates.onRow lin3xg2_dates.rowsDF) _ lin3xe5_level.rootT32 (lin3xg8_line.onRow_ext _ _ n_xg2_dates_rowsDF_ok) lin3xg8_line.q_xe5_level_rootT32_ok). reflexivity. Qed.
