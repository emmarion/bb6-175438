(* lin3ya2_any (written by work/lin3ya2/gen.py): fast copies of the checkers lin3exv_reg.kidS, lin3exv_reg.occThreeT, lin3xs4_kid.kidProdT, lin3xs4_line.lineProdT, lin3xs4_over.prodAny, lin3xs9_reg.firstT, lin3xt7_reg.fullRootT, lin3xt7_reg.occAnyT.
   v_MODULE_NAME = the definition of lin3MODULE.NAME with the row loops of lin3xt5_base, lin3xt5_line, lin3ya2_line, lin3ya2_uni and the products of lin3xg8_pow; v_.._ok: it is EQUAL to the old one for all arguments.  43 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3e27_geo.
From L3 Require lin3ex4_kid.
From L3 Require lin3ex4_pass.
From L3 Require lin3ex6u_base.
From L3 Require lin3exv_num.
From L3 Require lin3exv_reg.
From L3 Require lin3exv_two2.
From L3 Require lin3w48_c_w11_tests.
From L3 Require lin3w48_c_w12_level.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_c_w18_two.
From L3 Require lin3w48_c_y01g_num.
From L3 Require lin3w48_c_y01h_three.
From L3 Require lin3w48_fast.
From L3 Require lin3w48_pow.
From L3 Require lin3w54_wfast.
From L3 Require lin3x92_level.
From L3 Require lin3xd9_reg.
From L3 Require lin3xe0_reg.
From L3 Require lin3xe1_wire.
From L3 Require lin3xe2_num.
From L3 Require lin3xe5_level.
From L3 Require lin3xe6_odd.
From L3 Require lin3xf2_num.
From L3 Require lin3xf3_level.
From L3 Require lin3xf3_olevel.
From L3 Require lin3xf3_qlevel.
From L3 Require lin3xf5_kid.
From L3 Require lin3xg0_reg.
From L3 Require lin3xg2_dates.
From L3 Require lin3xg2_level.
From L3 Require lin3xg2_num.
From L3 Require lin3xg8_line.
From L3 Require lin3xh0_reg.
From L3 Require lin3xh1_reg.
From L3 Require lin3xh4_pass.
From L3 Require lin3xi2_face.
From L3 Require lin3xi2_num.
From L3 Require lin3xi2_reg.
From L3 Require lin3xi3_level.
From L3 Require lin3xi9_reg.
From L3 Require lin3xj2_pass.
From L3 Require lin3xk4_wide.
From L3 Require lin3xm8_reg.
From L3 Require lin3xm9_pass.
From L3 Require lin3xp0_reg.
From L3 Require lin3xp1_reg.
From L3 Require lin3xp7_gone.
From L3 Require lin3xs4_kid.
From L3 Require lin3xs4_line.
From L3 Require lin3xs4_over.
From L3 Require lin3xs4_reg.
From L3 Require lin3xs9_kid.
From L3 Require lin3xs9_reg.
From L3 Require lin3xt7_reg.
From L3 Require lin3xt7_root.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From L3 Require lin3y04_switch.
From L3 Require lin3ya2_line.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_high.
From L3 Require Import lin3xg8_line.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xh0_fastgen.
From L3 Require Import lin3xm2_fastgen.
From L3 Require Import lin3xm8_fastgen.
From L3 Require Import lin3xp0_fastgen.
From L3 Require Import lin3xp1_fastgen.
From L3 Require Import lin3xp7_fastgen.
From L3 Require Import lin3xt5_base.
From L3 Require Import lin3xt5_line.
From L3 Require Import lin3xt5_reg.
From L3 Require Import lin3ya2_lin.
From L3 Require Import lin3ya2_line.
From L3 Require Import lin3ya2_uni.
From L3 Require Import lin3ya2_line0 lin3ya2_lin0 lin3ya2_numsk lin3ya2_tail lin3ya2_reg0.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Ltac eqv rw := eqs rw;repeat (match goal with |- context[match ?x with _ => _ end] => is_var x;destruct x end;eqs rw).
Definition v_exv_num_zeroRowS := ltac:(let b:=eval cbv delta [lin3exv_num.zeroRowS] in lin3exv_num.zeroRowS in let b:=eval pattern lin3w48_c_w11_tests.safeT,lin3w48_c_w18_two.over3T,lin3xi2_num.cap5T in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_w11_tests_safeT q_w48_c_w18_two_over3T q_xi2_num_cap5T) in exact r end).
Lemma v_exv_num_zeroRowS_ok (k : nat) (U M X : BinNums.Z) : v_exv_num_zeroRowS k U M X=lin3exv_num.zeroRowS k U M X.
Proof. unfold v_exv_num_zeroRowS,lin3exv_num.zeroRowS. cbv zeta. eqv ltac:(rewrite ?q_w48_c_w11_tests_safeT_ok,?q_w48_c_w18_two_over3T_ok,?q_xi2_num_cap5T_ok). Qed.
Definition v_exv_two2_under2T := ltac:(let b:=eval cbv delta [lin3exv_two2.under2T] in lin3exv_two2.under2T in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma v_exv_two2_under2T_ok (k j : nat) (U I X : BinNums.Z) : v_exv_two2_under2T k j U I X=lin3exv_two2.under2T k j U I X.
Proof. unfold v_exv_two2_under2T,lin3exv_two2.under2T. cbv zeta. eqv ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition v_exv_reg_kidS := ltac:(let b:=eval cbv delta [lin3exv_reg.kidS] in lin3exv_reg.kidS in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3y03_gap.gapT,lin3exv_num.zeroRowS,lin3exv_two2.under2T,lin3w48_fast.restF in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_y03_gap_gapT v_exv_num_zeroRowS v_exv_two2_under2T restN) in exact r end).
Lemma v_exv_reg_kidS_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_exv_reg_kidS n0 z r=lin3exv_reg.kidS n0 z r.
Proof. unfold v_exv_reg_kidS,lin3exv_reg.kidS. cbv zeta. eqv ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?q_y03_gap_gapT_ok,?v_exv_num_zeroRowS_ok,?v_exv_two2_under2T_ok,?restN_ok). Qed.
Definition v_exv_reg_occThreeT := ltac:(let b:=eval cbv delta [lin3exv_reg.occThreeT] in lin3exv_reg.occThreeT in let b:=eval pattern lin3y03_level.commonT in b in match b with ?G _ => let r:=eval cbv beta in (G n_y03_level_commonT) in exact r end).
Lemma v_exv_reg_occThreeT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_exv_reg_occThreeT n0 z r=lin3exv_reg.occThreeT n0 z r.
Proof. unfold v_exv_reg_occThreeT,lin3exv_reg.occThreeT. cbv zeta. eqv ltac:(rewrite ?n_y03_level_commonT_ok). Qed.
Definition v_xs4_kid_kidStopT := ltac:(let b:=eval cbv delta [lin3xs4_kid.kidStopT] in lin3xs4_kid.kidStopT in let b:=eval pattern lin3y03_gap.liftT,lin3x92_level.tollT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_gap_liftT q_x92_level_tollT) in exact r end).
Lemma v_xs4_kid_kidStopT_ok (k : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : v_xs4_kid_kidStopT k s Q=lin3xs4_kid.kidStopT k s Q.
Proof. unfold v_xs4_kid_kidStopT,lin3xs4_kid.kidStopT. cbv zeta. eqv ltac:(rewrite ?q_y03_gap_liftT_ok,?q_x92_level_tollT_ok). Qed.
Definition v_xs4_kid_kidFree := ltac:(let b:=eval cbv delta [lin3xs4_kid.kidFree] in lin3xs4_kid.kidFree in let b:=eval pattern lin3y03_gap.gapT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_gap_gapT) in exact r end).
Lemma v_xs4_kid_kidFree_ok (k : nat) (r : lin3y03_level.RegLevel) : v_xs4_kid_kidFree k r=lin3xs4_kid.kidFree k r.
Proof. unfold v_xs4_kid_kidFree,lin3xs4_kid.kidFree. cbv zeta. eqv ltac:(rewrite ?q_y03_gap_gapT_ok). Qed.
Definition v_xs4_kid_kidOcc := ltac:(let b:=eval cbv delta [lin3xs4_kid.kidOcc] in lin3xs4_kid.kidOcc in let b:=eval pattern lin3y03_gap.ogapT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_gap_ogapT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma v_xs4_kid_kidOcc_ok (k : nat) (r : lin3y03_level.RegLevel) : v_xs4_kid_kidOcc k r=lin3xs4_kid.kidOcc k r.
Proof. unfold v_xs4_kid_kidOcc,lin3xs4_kid.kidOcc. cbv zeta. eqv ltac:(rewrite ?q_y03_gap_ogapT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition v_xs4_kid_kidProdT := ltac:(let b:=eval cbv delta [lin3xs4_kid.kidProdT] in lin3xs4_kid.kidProdT in let b:=eval pattern lin3y03_level.commonT,lin3xs4_kid.kidStopT,lin3xs4_kid.kidFree,lin3xs4_kid.kidOcc in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G n_y03_level_commonT v_xs4_kid_kidStopT v_xs4_kid_kidFree v_xs4_kid_kidOcc) in exact r end).
Lemma v_xs4_kid_kidProdT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_xs4_kid_kidProdT n0 z r=lin3xs4_kid.kidProdT n0 z r.
Proof. unfold v_xs4_kid_kidProdT,lin3xs4_kid.kidProdT. cbv zeta. eqv ltac:(rewrite ?n_y03_level_commonT_ok,?v_xs4_kid_kidStopT_ok,?v_xs4_kid_kidFree_ok,?v_xs4_kid_kidOcc_ok). Qed.
Definition v_xh4_pass_shortT2 := ltac:(let b:=eval cbv delta [lin3xh4_pass.shortT2] in lin3xh4_pass.shortT2 in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma v_xh4_pass_shortT2_ok (k : nat) (Q : BinNums.Z) : v_xh4_pass_shortT2 k Q=lin3xh4_pass.shortT2 k Q.
Proof. unfold v_xh4_pass_shortT2,lin3xh4_pass.shortT2. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition v_xj2_pass_fourLeanT := ltac:(let b:=eval cbv delta [lin3xj2_pass.fourLeanT] in lin3xj2_pass.fourLeanT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma v_xj2_pass_fourLeanT_ok (k : nat) (Q : BinNums.Z) : v_xj2_pass_fourLeanT k Q=lin3xj2_pass.fourLeanT k Q.
Proof. unfold v_xj2_pass_fourLeanT,lin3xj2_pass.fourLeanT. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition v_xm9_pass_twoLeanT := ltac:(let b:=eval cbv delta [lin3xm9_pass.twoLeanT] in lin3xm9_pass.twoLeanT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma v_xm9_pass_twoLeanT_ok (k : nat) (Q : BinNums.Z) : v_xm9_pass_twoLeanT k Q=lin3xm9_pass.twoLeanT k Q.
Proof. unfold v_xm9_pass_twoLeanT,lin3xm9_pass.twoLeanT. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition v_xs4_line_passAny := ltac:(let b:=eval cbv delta [lin3xs4_line.passAny] in lin3xs4_line.passAny in let b:=eval pattern lin3w48_c_y01g_num.oneT,lin3w48_c_y01g_num.twoT,lin3w48_c_y01g_num.shortT,lin3w48_c_y01g_num.fullT,lin3w48_c_y01h_three.threeT,lin3w48_c_y01g_num.fourT,lin3xh4_pass.shortT2,lin3xj2_pass.fourLeanT,lin3xm9_pass.twoLeanT,lin3xi3_level.collT in b in match b with ?G _ _ _ _ _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_oneT q_w48_c_y01g_num_twoT q_w48_c_y01g_num_shortT q_w48_c_y01g_num_fullT q_w48_c_y01h_three_threeT q_w48_c_y01g_num_fourT v_xh4_pass_shortT2 v_xj2_pass_fourLeanT v_xm9_pass_twoLeanT q_xi3_level_collT) in exact r end).
Lemma v_xs4_line_passAny_ok (k : nat) (Q : BinNums.Z) : v_xs4_line_passAny k Q=lin3xs4_line.passAny k Q.
Proof. unfold v_xs4_line_passAny,lin3xs4_line.passAny. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_oneT_ok,?q_w48_c_y01g_num_twoT_ok,?q_w48_c_y01g_num_shortT_ok,?q_w48_c_y01g_num_fullT_ok,?q_w48_c_y01h_three_threeT_ok,?q_w48_c_y01g_num_fourT_ok,?v_xh4_pass_shortT2_ok,?v_xj2_pass_fourLeanT_ok,?v_xm9_pass_twoLeanT_ok,?q_xi3_level_collT_ok). Qed.
Definition v_xk4_wide_rowsK := ltac:(let b:=eval cbv delta [lin3xk4_wide.rowsK] in lin3xk4_wide.rowsK in let b:=eval pattern lin3xk4_wide.numsK in b in match b with ?G _ => let r:=eval cbv beta in (G numsKN) in exact r end).
Lemma v_xk4_wide_rowsK_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : v_xk4_wide_rowsK ka M c X m hx qx D C Q=lin3xk4_wide.rowsK ka M c X m hx qx D C Q.
Proof. unfold v_xk4_wide_rowsK,lin3xk4_wide.rowsK. cbv zeta. eqv ltac:(rewrite ?lin3ya2_numsk.numsKN_s). Qed.
Definition v_xf3_level_rowsX := ltac:(let b:=eval cbv delta [lin3xf3_level.rowsX] in lin3xf3_level.rowsX in let b:=eval pattern lin3xf3_level.numsX in b in match b with ?G _ => let r:=eval cbv beta in (G numsXN) in exact r end).
Lemma v_xf3_level_rowsX_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : v_xf3_level_rowsX ka M c X m hx qx D C Q=lin3xf3_level.rowsX ka M c X m hx qx D C Q.
Proof. unfold v_xf3_level_rowsX,lin3xf3_level.rowsX. cbv zeta. eqv ltac:(rewrite ?lin3ya2_line.numsXN_s). Qed.
Definition v_xf3_level_tableX := ltac:(let b:=eval cbv delta [lin3xf3_level.tableX] in lin3xf3_level.tableX in let b:=eval pattern lin3xf3_level.rowsX in b in match b with ?G _ => let r:=eval cbv beta in (G v_xf3_level_rowsX) in exact r end).
Lemma v_xf3_level_tableX_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf3_level_tableX N r=lin3xf3_level.tableX N r.
Proof. unfold v_xf3_level_tableX,lin3xf3_level.tableX. cbv zeta. eqv ltac:(rewrite ?v_xf3_level_rowsX_ok). Qed.
Definition v_xf3_level_baseX := ltac:(let b:=eval cbv delta [lin3xf3_level.baseX] in lin3xf3_level.baseX in let b:=eval pattern lin3xf3_level.rootsX,lin3xf3_level.tableX in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xf3_level_rootsX v_xf3_level_tableX) in exact r end).
Lemma v_xf3_level_baseX_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xf3_level_baseX N r=lin3xf3_level.baseX N r.
Proof. unfold v_xf3_level_baseX,lin3xf3_level.baseX. cbv zeta. eqv ltac:(rewrite ?q_xf3_level_rootsX_ok,?v_xf3_level_tableX_ok). Qed.
Definition v_xs4_line_restT (N:nat) (r:lin3ex6u_base.LineLevel) : bool :=
 if lin3xg8_line.q_xg2_level_baseG (lin3xg2_dates.onRow v_xk4_wide_rowsK) lin3xg8_line.q_xe5_level_rootT32 N (lin3xe1_wire.asPass r) then true
 else if v_xf3_olevel_baseO N r then true else if v_xf3_qlevel_baseO N r then true else v_xf3_level_baseX N r.
Lemma v_xs4_line_restT_ok N r : v_xs4_line_restT N r=lin3xs4_line.restT N r.
Proof. unfold v_xs4_line_restT,lin3xs4_line.restT. rewrite (lin3xg8_line.q_xg2_level_baseG_ok _ (lin3xg2_dates.onRow lin3xk4_wide.rowsK) _ lin3xe5_level.rootT32 (lin3xg8_line.onRow_ext _ _ v_xk4_wide_rowsK_ok) lin3xg8_line.q_xe5_level_rootT32_ok),v_xf3_olevel_baseO_ok,v_xf3_qlevel_baseO_ok,v_xf3_level_baseX_ok. reflexivity. Qed.
Definition v_xs4_line_lineProdT := ltac:(let b:=eval cbv delta [lin3xs4_line.lineProdT] in lin3xs4_line.lineProdT in let b:=eval pattern lin3xs4_line.passAny,lin3xs4_line.restT in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_xs4_line_passAny v_xs4_line_restT) in exact r end).
Lemma v_xs4_line_lineProdT_ok (N : nat) (r : lin3ex6u_base.LineLevel) : v_xs4_line_lineProdT N r=lin3xs4_line.lineProdT N r.
Proof. unfold v_xs4_line_lineProdT,lin3xs4_line.lineProdT. cbv zeta. eqv ltac:(rewrite ?v_xs4_line_passAny_ok,?v_xs4_line_restT_ok). Qed.
Definition v_xs4_reg_goneStop := ltac:(let b:=eval cbv delta [lin3xs4_reg.goneStop] in lin3xs4_reg.goneStop in let b:=eval pattern lin3y03_num.stopT,lin3xf5_kid.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xf5_kid_overT) in exact r end).
Lemma v_xs4_reg_goneStop_ok (n0 : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : v_xs4_reg_goneStop n0 s Q=lin3xs4_reg.goneStop n0 s Q.
Proof. unfold v_xs4_reg_goneStop,lin3xs4_reg.goneStop. cbv zeta. eqv ltac:(rewrite ?q_y03_num_stopT_ok,?q_xf5_kid_overT_ok). Qed.
Definition v_xs4_reg_pinchStop := ltac:(let b:=eval cbv delta [lin3xs4_reg.pinchStop] in lin3xs4_reg.pinchStop in let b:=eval pattern lin3xm8_reg.twoLeanT,lin3xp0_reg.threeWideT,lin3xp1_reg.oneAnyT,lin3xi9_reg.shortS,lin3xg0_reg.gapT4 in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_xm8_reg_twoLeanT q_xp0_reg_threeWideT q_xp1_reg_oneAnyT q_xi9_reg_shortS q_xg0_reg_gapT4) in exact r end).
Lemma v_xs4_reg_pinchStop_ok (n0 : nat) (Q : BinNums.Z) : v_xs4_reg_pinchStop n0 Q=lin3xs4_reg.pinchStop n0 Q.
Proof. unfold v_xs4_reg_pinchStop,lin3xs4_reg.pinchStop. cbv zeta. eqv ltac:(rewrite ?q_xm8_reg_twoLeanT_ok,?q_xp0_reg_threeWideT_ok,?q_xp1_reg_oneAnyT_ok,?q_xi9_reg_shortS_ok,?q_xg0_reg_gapT4_ok). Qed.
Definition v_xs4_reg_foldStop := ltac:(let b:=eval cbv delta [lin3xs4_reg.foldStop] in lin3xs4_reg.foldStop in let b:=eval pattern lin3y03_num.stopT,lin3xp0_reg.threeWideT,lin3xi9_reg.shortS,lin3xd9_reg.mergeT,lin3xe0_reg.lateT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xp0_reg_threeWideT q_xi9_reg_shortS q_xd9_reg_mergeT q_xe0_reg_lateT) in exact r end).
Lemma v_xs4_reg_foldStop_ok (n0 : nat) (Q : BinNums.Z) : v_xs4_reg_foldStop n0 Q=lin3xs4_reg.foldStop n0 Q.
Proof. unfold v_xs4_reg_foldStop,lin3xs4_reg.foldStop. cbv zeta. eqv ltac:(rewrite ?q_y03_num_stopT_ok,?q_xp0_reg_threeWideT_ok,?q_xi9_reg_shortS_ok,?q_xd9_reg_mergeT_ok,?q_xe0_reg_lateT_ok). Qed.
Definition v_xs4_reg_oneStop := ltac:(let b:=eval cbv delta [lin3xs4_reg.oneStop] in lin3xs4_reg.oneStop in let b:=eval pattern lin3xs4_reg.goneStop,lin3y03_num.stopT,lin3xs4_reg.pinchStop,lin3xs4_reg.foldStop in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G v_xs4_reg_goneStop q_y03_num_stopT v_xs4_reg_pinchStop v_xs4_reg_foldStop) in exact r end).
Lemma v_xs4_reg_oneStop_ok (n0 : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : v_xs4_reg_oneStop n0 s Q=lin3xs4_reg.oneStop n0 s Q.
Proof. unfold v_xs4_reg_oneStop,lin3xs4_reg.oneStop. cbv zeta. eqv ltac:(rewrite ?v_xs4_reg_goneStop_ok,?q_y03_num_stopT_ok,?v_xs4_reg_pinchStop_ok,?v_xs4_reg_foldStop_ok). Qed.
Definition v_xs4_reg_twoStop := ltac:(let b:=eval cbv delta [lin3xs4_reg.twoStop] in lin3xs4_reg.twoStop in let b:=eval pattern lin3y03_num.stopT,lin3y03_gap.liftT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_gap_liftT) in exact r end).
Lemma v_xs4_reg_twoStop_ok (n0 : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : v_xs4_reg_twoStop n0 s Q=lin3xs4_reg.twoStop n0 s Q.
Proof. unfold v_xs4_reg_twoStop,lin3xs4_reg.twoStop. cbv zeta. eqv ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_gap_liftT_ok). Qed.
Definition v_xs4_reg_secT := ltac:(let b:=eval cbv delta [lin3xs4_reg.secT] in lin3xs4_reg.secT in let b:=eval pattern lin3w48_fast.cutE,lin3w48_fast.direct,lin3y03_level.oddF,lin3xe6_odd.oddAF,lin3w54_wfast.evenRowE,lin3y03_level.paidF in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_w48_fast_direct q_y03_level_oddF q_xe6_odd_oddAF q_w54_wfast_evenRowE q_y03_level_paidF) in exact r end).
Lemma v_xs4_reg_secT_ok (k : nat) (X F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : v_xs4_reg_secT k X F U kd=lin3xs4_reg.secT k X F U kd.
Proof. unfold v_xs4_reg_secT,lin3xs4_reg.secT. cbv zeta. eqv ltac:(rewrite ?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok,?q_y03_level_oddF_ok,?q_xe6_odd_oddAF_ok,?q_w54_wfast_evenRowE_ok,?q_y03_level_paidF_ok). Qed.
Definition v_xs4_reg_occOne := ltac:(let b:=eval cbv delta [lin3xs4_reg.occOne] in lin3xs4_reg.occOne in let b:=eval pattern lin3xs4_reg.secT,lin3y03_num.rootT,lin3xh1_reg.rootW in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G v_xs4_reg_secT q_y03_num_rootT q_xh1_reg_rootW) in exact r end).
Lemma v_xs4_reg_occOne_ok (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : v_xs4_reg_occOne one k X r C F U kd=lin3xs4_reg.occOne one k X r C F U kd.
Proof. unfold v_xs4_reg_occOne,lin3xs4_reg.occOne. cbv zeta. eqv ltac:(rewrite ?v_xs4_reg_secT_ok,?q_y03_num_rootT_ok,?q_xh1_reg_rootW_ok). Qed.
Definition v_xs4_reg_occThree := ltac:(let b:=eval cbv delta [lin3xs4_reg.occThree] in lin3xs4_reg.occThree in let b:=eval pattern lin3y03_num.rootT,lin3xs4_reg.secT,lin3w48_fast.cutE,lin3w48_fast.direct,lin3xp7_gone.goneTwoT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_rootT v_xs4_reg_secT q_w48_fast_cutE q_w48_fast_direct q_xp7_gone_goneTwoT) in exact r end).
Lemma v_xs4_reg_occThree_ok (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : v_xs4_reg_occThree k X r C F U kd=lin3xs4_reg.occThree k X r C F U kd.
Proof. unfold v_xs4_reg_occThree,lin3xs4_reg.occThree. cbv zeta. eqv ltac:(rewrite ?q_y03_num_rootT_ok,?v_xs4_reg_secT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok,?q_xp7_gone_goneTwoT_ok). Qed.
Definition v_xs4_reg_occT := ltac:(let b:=eval cbv delta [lin3xs4_reg.occT] in lin3xs4_reg.occT in let b:=eval pattern lin3xs4_reg.occOne,lin3xs4_reg.occThree in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_xs4_reg_occOne v_xs4_reg_occThree) in exact r end).
Lemma v_xs4_reg_occT_ok (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : v_xs4_reg_occT one k X r C F U kd=lin3xs4_reg.occT one k X r C F U kd.
Proof. unfold v_xs4_reg_occT,lin3xs4_reg.occT. cbv zeta. eqv ltac:(rewrite ?v_xs4_reg_occOne_ok,?v_xs4_reg_occThree_ok). Qed.
Definition v_xs4_reg_headT := ltac:(let b:=eval cbv delta [lin3xs4_reg.headT] in lin3xs4_reg.headT in let b:=eval pattern lin3y03_num.rootT,lin3xs4_reg.secT,lin3xs4_reg.occT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_rootT v_xs4_reg_secT v_xs4_reg_occT) in exact r end).
Lemma v_xs4_reg_headT_ok (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : v_xs4_reg_headT one k X r C F U kd=lin3xs4_reg.headT one k X r C F U kd.
Proof. unfold v_xs4_reg_headT,lin3xs4_reg.headT. cbv zeta. eqv ltac:(rewrite ?q_y03_num_rootT_ok,?v_xs4_reg_secT_ok,?v_xs4_reg_occT_ok). Qed.
Definition v_xs4_reg_zeroT2 := ltac:(let b:=eval cbv delta [lin3xs4_reg.zeroT2] in lin3xs4_reg.zeroT2 in let b:=eval pattern lin3xi2_num.zeroRowT,lin3xi2_face.threeOK,lin3w48_fast.restF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_num_zeroRowT q_xi2_face_threeOK restN) in exact r end).
Lemma v_xs4_reg_zeroT2_ok (k z : nat) (X F U2 : BinNums.Z) (rows : list (prod BinNums.Z lin3xe2_num.rkind)) : v_xs4_reg_zeroT2 k z X F U2 rows=lin3xs4_reg.zeroT2 k z X F U2 rows.
Proof. unfold v_xs4_reg_zeroT2,lin3xs4_reg.zeroT2. cbv zeta. eqv ltac:(rewrite ?q_xi2_num_zeroRowT_ok,?q_xi2_face_threeOK_ok,?restN_ok). Qed.
Definition v_xs4_reg_zeroPart := ltac:(let b:=eval cbv delta [lin3xs4_reg.zeroPart] in lin3xs4_reg.zeroPart in let b:=eval pattern lin3y03_num.rootT,lin3xs4_reg.zeroT2 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_rootT v_xs4_reg_zeroT2) in exact r end).
Lemma v_xs4_reg_zeroPart_ok (k z : nat) (X F : BinNums.Z) (t : lin3xs4_reg.ProdLevel) : v_xs4_reg_zeroPart k z X F t=lin3xs4_reg.zeroPart k z X F t.
Proof. unfold v_xs4_reg_zeroPart,lin3xs4_reg.zeroPart. cbv zeta. eqv ltac:(rewrite ?q_y03_num_rootT_ok,?v_xs4_reg_zeroT2_ok). Qed.
Definition v_xs4_reg_partsT := ltac:(let b:=eval cbv delta [lin3xs4_reg.partsT] in lin3xs4_reg.partsT in let b:=eval pattern lin3xs4_reg.headT,lin3xs4_reg.tailT,lin3xs4_reg.zeroPart in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G v_xs4_reg_headT tailN v_xs4_reg_zeroPart) in exact r end).
Lemma v_xs4_reg_partsT_ok (n0 z : nat) (one : bool) (t : lin3xs4_reg.ProdLevel) : v_xs4_reg_partsT n0 z one t=lin3xs4_reg.partsT n0 z one t.
Proof. unfold v_xs4_reg_partsT,lin3xs4_reg.partsT. cbv zeta. eqv ltac:(rewrite ?v_xs4_reg_headT_ok,?tailN_ok,?v_xs4_reg_zeroPart_ok). Qed.
Definition v_xs4_reg_prodLevelT := ltac:(let b:=eval cbv delta [lin3xs4_reg.prodLevelT] in lin3xs4_reg.prodLevelT in let b:=eval pattern lin3xs4_reg.oneStop,lin3xs4_reg.twoStop,lin3xs4_reg.partsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G v_xs4_reg_oneStop v_xs4_reg_twoStop v_xs4_reg_partsT) in exact r end).
Lemma v_xs4_reg_prodLevelT_ok (n0 z : nat) (t : lin3xs4_reg.ProdLevel) : v_xs4_reg_prodLevelT n0 z t=lin3xs4_reg.prodLevelT n0 z t.
Proof. unfold v_xs4_reg_prodLevelT,lin3xs4_reg.prodLevelT. cbv zeta. eqv ltac:(rewrite ?v_xs4_reg_oneStop_ok,?v_xs4_reg_twoStop_ok,?v_xs4_reg_partsT_ok). Qed.
Definition v_xs4_over_prodAny := ltac:(let b:=eval cbv delta [lin3xs4_over.prodAny] in lin3xs4_over.prodAny in let b:=eval pattern lin3xs4_reg.prodLevelT in b in match b with ?G _ => let r:=eval cbv beta in (G v_xs4_reg_prodLevelT) in exact r end).
Lemma v_xs4_over_prodAny_ok (n0 z : nat) (t : lin3xh0_reg.anyLevel) : v_xs4_over_prodAny n0 z t=lin3xs4_over.prodAny n0 z t.
Proof. unfold v_xs4_over_prodAny,lin3xs4_over.prodAny. cbv zeta. eqv ltac:(rewrite ?v_xs4_reg_prodLevelT_ok). Qed.
Definition v_xs9_reg_markT := ltac:(let b:=eval cbv delta [lin3xs9_reg.markT] in lin3xs9_reg.markT in let b:=eval pattern lin3y03_gap.liftT,lin3x92_level.tollT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_gap_liftT q_x92_level_tollT) in exact r end).
Lemma v_xs9_reg_markT_ok (k : nat) (r : lin3y03_level.RegLevel) : v_xs9_reg_markT k r=lin3xs9_reg.markT k r.
Proof. unfold v_xs9_reg_markT,lin3xs9_reg.markT. cbv zeta. eqv ltac:(rewrite ?q_y03_gap_liftT_ok,?q_x92_level_tollT_ok). Qed.
Definition v_xs9_reg_firstG := ltac:(let b:=eval cbv delta [lin3xs9_reg.firstG] in lin3xs9_reg.firstG in let b:=eval pattern lin3xs9_reg.markT in b in match b with ?G _ => let r:=eval cbv beta in (G v_xs9_reg_markT) in exact r end).
Lemma v_xs9_reg_firstG_ok (cm : bool) (n0 z : nat) (r : lin3y03_level.RegLevel) : v_xs9_reg_firstG cm n0 z r=lin3xs9_reg.firstG cm n0 z r.
Proof. unfold v_xs9_reg_firstG,lin3xs9_reg.firstG. cbv zeta. eqv ltac:(rewrite ?v_xs9_reg_markT_ok). Qed.
Definition v_xs9_reg_firstT := ltac:(let b:=eval cbv delta [lin3xs9_reg.firstT] in lin3xs9_reg.firstT in let b:=eval pattern lin3xs9_reg.firstG,lin3y03_level.commonT in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_xs9_reg_firstG n_y03_level_commonT) in exact r end).
Lemma v_xs9_reg_firstT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_xs9_reg_firstT n0 z r=lin3xs9_reg.firstT n0 z r.
Proof. unfold v_xs9_reg_firstT,lin3xs9_reg.firstT. cbv zeta. eqv ltac:(rewrite ?v_xs9_reg_firstG_ok,?n_y03_level_commonT_ok). Qed.
Definition v_xt7_reg_commonR := ltac:(let b:=eval cbv delta [lin3xt7_reg.commonR] in lin3xt7_reg.commonR in let b:=eval pattern lin3y03_num.stopT,lin3y03_level.rowsT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_stopT n_y03_level_rowsT) in exact r end).
Lemma v_xt7_reg_commonR_ok (n0 z : nat) (rt : bool) (r : lin3y03_level.RegLevel) : v_xt7_reg_commonR n0 z rt r=lin3xt7_reg.commonR n0 z rt r.
Proof. unfold v_xt7_reg_commonR,lin3xt7_reg.commonR. cbv zeta. eqv ltac:(rewrite ?q_y03_num_stopT_ok,?n_y03_level_rowsT_ok). Qed.
Definition v_xt7_root_dateT := ltac:(let b:=eval cbv delta [lin3xt7_root.dateT] in lin3xt7_root.dateT in let b:=eval pattern lin3y03_num.limitP,lin3y03_num.aboveP in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_limitP q_y03_num_aboveP) in exact r end).
Lemma v_xt7_root_dateT_ok (k : nat) (C : BinNums.Z) : v_xt7_root_dateT k C=lin3xt7_root.dateT k C.
Proof. unfold v_xt7_root_dateT,lin3xt7_root.dateT. cbv zeta. eqv ltac:(rewrite ?q_y03_num_limitP_ok,?q_y03_num_aboveP_ok). Qed.
Definition v_xt7_root_rootFullT := ltac:(let b:=eval cbv delta [lin3xt7_root.rootFullT] in lin3xt7_root.rootFullT in let b:=eval pattern lin3xt7_root.dateT,lin3y03_num.aboveP,lin3y03_num.classT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G v_xt7_root_dateT q_y03_num_aboveP q_y03_num_classT) in exact r end).
Lemma v_xt7_root_rootFullT_ok (k : nat) (C : BinNums.Z) : v_xt7_root_rootFullT k C=lin3xt7_root.rootFullT k C.
Proof. unfold v_xt7_root_rootFullT,lin3xt7_root.rootFullT. cbv zeta. eqv ltac:(rewrite ?v_xt7_root_dateT_ok,?q_y03_num_aboveP_ok,?q_y03_num_classT_ok). Qed.
Definition v_xt7_reg_fullRootT := ltac:(let b:=eval cbv delta [lin3xt7_reg.fullRootT] in lin3xt7_reg.fullRootT in let b:=eval pattern lin3xt7_reg.commonR,lin3xt7_root.rootFullT in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_xt7_reg_commonR v_xt7_root_rootFullT) in exact r end).
Lemma v_xt7_reg_fullRootT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_xt7_reg_fullRootT n0 z r=lin3xt7_reg.fullRootT n0 z r.
Proof. unfold v_xt7_reg_fullRootT,lin3xt7_reg.fullRootT. cbv zeta. eqv ltac:(rewrite ?v_xt7_reg_commonR_ok,?v_xt7_root_rootFullT_ok). Qed.
Definition v_xt7_root_occUpT := ltac:(let b:=eval cbv delta [lin3xt7_root.occUpT] in lin3xt7_root.occUpT in let b:=eval pattern lin3y03_num.underP in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_num_underP) in exact r end).
Lemma v_xt7_root_occUpT_ok (k : nat) (C : BinNums.Z) : v_xt7_root_occUpT k C=lin3xt7_root.occUpT k C.
Proof. unfold v_xt7_root_occUpT,lin3xt7_root.occUpT. cbv zeta. eqv ltac:(rewrite ?q_y03_num_underP_ok). Qed.
Definition v_xt7_root_rootOccT := ltac:(let b:=eval cbv delta [lin3xt7_root.rootOccT] in lin3xt7_root.rootOccT in let b:=eval pattern lin3xt7_root.dateT,lin3xt7_root.occUpT in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_xt7_root_dateT v_xt7_root_occUpT) in exact r end).
Lemma v_xt7_root_rootOccT_ok (k : nat) (C : BinNums.Z) : v_xt7_root_rootOccT k C=lin3xt7_root.rootOccT k C.
Proof. unfold v_xt7_root_rootOccT,lin3xt7_root.rootOccT. cbv zeta. eqv ltac:(rewrite ?v_xt7_root_dateT_ok,?v_xt7_root_occUpT_ok). Qed.
Definition v_xt7_reg_occAnyT := ltac:(let b:=eval cbv delta [lin3xt7_reg.occAnyT] in lin3xt7_reg.occAnyT in let b:=eval pattern lin3xt7_reg.commonR,lin3xt7_root.rootOccT in b in match b with ?G _ _ => let r:=eval cbv beta in (G v_xt7_reg_commonR v_xt7_root_rootOccT) in exact r end).
Lemma v_xt7_reg_occAnyT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : v_xt7_reg_occAnyT n0 z r=lin3xt7_reg.occAnyT n0 z r.
Proof. unfold v_xt7_reg_occAnyT,lin3xt7_reg.occAnyT. cbv zeta. eqv ltac:(rewrite ?v_xt7_reg_commonR_ok,?v_xt7_root_rootOccT_ok). Qed.
