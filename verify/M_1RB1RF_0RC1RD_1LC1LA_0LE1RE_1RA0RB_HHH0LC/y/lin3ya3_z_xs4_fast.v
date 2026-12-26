(* lin3ya3_z_xs4_fast: lin3xs4_fast over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3f27_link.
From L3 Require lin3ya0_z_w48_fast.
From L3 Require lin3ya0_z_w54_wfast.
From L3 Require lin3ya0_z_xd9_reg.
From L3 Require lin3ya0_z_xe0_reg.
From L3 Require lin3xe2_num lin3ya3_z_xe2_num.
From L3 Require lin3ya0_z_xe6_odd.
From L3 Require lin3ya0_z_xf5_kid.
From L3 Require lin3ya0_z_xg0_reg.
From L3 Require lin3ya0_z_xh1_reg.
From L3 Require lin3ya0_z_xi9_reg.
From L3 Require lin3ya0_z_xm8_reg.
From L3 Require lin3ya0_z_xp0_reg.
From L3 Require lin3ya0_z_xp1_reg.
From L3 Require lin3xs4_reg lin3ya3_z_xs4_reg.
From L3 Require lin3ya0_z_y03_gap.
From L3 Require lin3ya0_z_y03_level.
From L3 Require lin3y03_num lin3ya0_z_y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_high lin3ya0_z_xg8_high lin3ya3_z_xg8_high.
From L3 Require Import lin3xg8_more lin3ya0_z_xg8_more.
From L3 Require Import lin3xg8_pow lin3ya0_z_xg8_pow.
From L3 Require Import lin3xg8_reg lin3ya0_z_xg8_reg.
From L3 Require Import lin3xh0_fastgen lin3ya0_z_xh0_fastgen.
From L3 Require Import lin3xm2_fastgen lin3ya0_z_xm2_fastgen.
From L3 Require Import lin3xm8_fastgen lin3ya0_z_xm8_fastgen.
From L3 Require Import lin3xp0_fastgen lin3ya0_z_xp0_fastgen.
From L3 Require Import lin3xp1_fastgen lin3ya0_z_xp1_fastgen.
From L3 Require Import lin3xp7_fastgen lin3ya0_z_xp7_fastgen.
From L3 Require Import lin3xg8_tac.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xs4_fast.
Local Open Scope Z_scope.
Definition q_xs4_reg_goneStop {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xs4_reg.goneStop] in lin3ya3_z_xs4_reg.goneStop in let b:=eval pattern lin3ya0_z_y03_num.stopT,lin3ya0_z_xf5_kid.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xf5_kid_overT) in exact r end).
Lemma q_xs4_reg_goneStop_ok {wdt:lin3ya0_width.Width} (n0 : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : q_xs4_reg_goneStop n0 s Q=lin3ya3_z_xs4_reg.goneStop n0 s Q.
Proof. unfold q_xs4_reg_goneStop,lin3ya3_z_xs4_reg.goneStop. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_stopT @q_y03_num_stopT_ok;lin3ya0_width.swap @q_xf5_kid_overT @q_xf5_kid_overT_ok). Qed.
Definition q_xs4_reg_pinchStop {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xs4_reg.pinchStop] in lin3ya3_z_xs4_reg.pinchStop in let b:=eval pattern lin3ya0_z_xm8_reg.twoLeanT,lin3ya0_z_xp0_reg.threeWideT,lin3ya0_z_xp1_reg.oneAnyT,lin3ya0_z_xi9_reg.shortS,lin3ya0_z_xg0_reg.gapT4 in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_xm8_reg_twoLeanT q_xp0_reg_threeWideT q_xp1_reg_oneAnyT q_xi9_reg_shortS q_xg0_reg_gapT4) in exact r end).
Lemma q_xs4_reg_pinchStop_ok {wdt:lin3ya0_width.Width} (n0 : nat) (Q : BinNums.Z) : q_xs4_reg_pinchStop n0 Q=lin3ya3_z_xs4_reg.pinchStop n0 Q.
Proof. unfold q_xs4_reg_pinchStop,lin3ya3_z_xs4_reg.pinchStop. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xm8_reg_twoLeanT @q_xm8_reg_twoLeanT_ok;lin3ya0_width.swap @q_xp0_reg_threeWideT @q_xp0_reg_threeWideT_ok;lin3ya0_width.swap @q_xp1_reg_oneAnyT @q_xp1_reg_oneAnyT_ok;lin3ya0_width.swap @q_xi9_reg_shortS @q_xi9_reg_shortS_ok;lin3ya0_width.swap @q_xg0_reg_gapT4 @q_xg0_reg_gapT4_ok). Qed.
Definition q_xs4_reg_foldStop {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xs4_reg.foldStop] in lin3ya3_z_xs4_reg.foldStop in let b:=eval pattern lin3ya0_z_y03_num.stopT,lin3ya0_z_xp0_reg.threeWideT,lin3ya0_z_xi9_reg.shortS,lin3ya0_z_xd9_reg.mergeT,lin3ya0_z_xe0_reg.lateT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xp0_reg_threeWideT q_xi9_reg_shortS q_xd9_reg_mergeT q_xe0_reg_lateT) in exact r end).
Lemma q_xs4_reg_foldStop_ok {wdt:lin3ya0_width.Width} (n0 : nat) (Q : BinNums.Z) : q_xs4_reg_foldStop n0 Q=lin3ya3_z_xs4_reg.foldStop n0 Q.
Proof. unfold q_xs4_reg_foldStop,lin3ya3_z_xs4_reg.foldStop. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_stopT @q_y03_num_stopT_ok;lin3ya0_width.swap @q_xp0_reg_threeWideT @q_xp0_reg_threeWideT_ok;lin3ya0_width.swap @q_xi9_reg_shortS @q_xi9_reg_shortS_ok;lin3ya0_width.swap @q_xd9_reg_mergeT @q_xd9_reg_mergeT_ok;lin3ya0_width.swap @q_xe0_reg_lateT @q_xe0_reg_lateT_ok). Qed.
Definition q_xs4_reg_oneStop {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xs4_reg.oneStop] in lin3ya3_z_xs4_reg.oneStop in let b:=eval pattern lin3ya3_z_xs4_reg.goneStop,lin3ya0_z_y03_num.stopT,lin3ya3_z_xs4_reg.pinchStop,lin3ya3_z_xs4_reg.foldStop in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_xs4_reg_goneStop q_y03_num_stopT q_xs4_reg_pinchStop q_xs4_reg_foldStop) in exact r end).
Lemma q_xs4_reg_oneStop_ok {wdt:lin3ya0_width.Width} (n0 : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : q_xs4_reg_oneStop n0 s Q=lin3ya3_z_xs4_reg.oneStop n0 s Q.
Proof. unfold q_xs4_reg_oneStop,lin3ya3_z_xs4_reg.oneStop. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xs4_reg_goneStop @q_xs4_reg_goneStop_ok;lin3ya0_width.swap @q_y03_num_stopT @q_y03_num_stopT_ok;lin3ya0_width.swap @q_xs4_reg_pinchStop @q_xs4_reg_pinchStop_ok;lin3ya0_width.swap @q_xs4_reg_foldStop @q_xs4_reg_foldStop_ok). Qed.
Definition q_xs4_reg_twoStop {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xs4_reg.twoStop] in lin3ya3_z_xs4_reg.twoStop in let b:=eval pattern lin3ya0_z_y03_num.stopT,lin3ya0_z_y03_gap.liftT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_gap_liftT) in exact r end).
Lemma q_xs4_reg_twoStop_ok {wdt:lin3ya0_width.Width} (n0 : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : q_xs4_reg_twoStop n0 s Q=lin3ya3_z_xs4_reg.twoStop n0 s Q.
Proof. unfold q_xs4_reg_twoStop,lin3ya3_z_xs4_reg.twoStop. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_stopT @q_y03_num_stopT_ok;lin3ya0_width.swap @q_y03_gap_liftT @q_y03_gap_liftT_ok). Qed.
Definition q_xs4_reg_secT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xs4_reg.secT] in lin3ya3_z_xs4_reg.secT in let b:=eval pattern lin3ya0_z_w48_fast.cutE,lin3ya0_z_w48_fast.direct,lin3ya0_z_y03_level.oddF,lin3ya0_z_xe6_odd.oddAF,lin3ya0_z_w54_wfast.evenRowE,lin3ya0_z_y03_level.paidF in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_w48_fast_direct q_y03_level_oddF q_xe6_odd_oddAF q_w54_wfast_evenRowE q_y03_level_paidF) in exact r end).
Lemma q_xs4_reg_secT_ok {wdt:lin3ya0_width.Width} (k : nat) (X F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xs4_reg_secT k X F U kd=lin3ya3_z_xs4_reg.secT k X F U kd.
Proof. unfold q_xs4_reg_secT,lin3ya3_z_xs4_reg.secT. cbv zeta. destruct kd;eqs ltac:(lin3ya0_width.swap @q_w48_fast_cutE @q_w48_fast_cutE_ok;lin3ya0_width.swap @q_w48_fast_direct @q_w48_fast_direct_ok;lin3ya0_width.swap @q_y03_level_oddF @q_y03_level_oddF_ok;lin3ya0_width.swap @q_xe6_odd_oddAF @q_xe6_odd_oddAF_ok;lin3ya0_width.swap @q_w54_wfast_evenRowE @q_w54_wfast_evenRowE_ok;lin3ya0_width.swap @q_y03_level_paidF @q_y03_level_paidF_ok). Qed.
Definition q_xs4_reg_occOne {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xs4_reg.occOne] in lin3ya3_z_xs4_reg.occOne in let b:=eval pattern lin3ya3_z_xs4_reg.secT,lin3ya0_z_y03_num.rootT,lin3ya0_z_xh1_reg.rootW in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xs4_reg_secT q_y03_num_rootT q_xh1_reg_rootW) in exact r end).
Lemma q_xs4_reg_occOne_ok {wdt:lin3ya0_width.Width} (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xs4_reg_occOne one k X r C F U kd=lin3ya3_z_xs4_reg.occOne one k X r C F U kd.
Proof. unfold q_xs4_reg_occOne,lin3ya3_z_xs4_reg.occOne. cbv zeta. destruct r;eqs ltac:(lin3ya0_width.swap @q_xs4_reg_secT @q_xs4_reg_secT_ok;lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xh1_reg_rootW @q_xh1_reg_rootW_ok). Qed.
Definition q_xs4_reg_tailT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xs4_reg.tailT] in lin3ya3_z_xs4_reg.tailT in let b:=eval pattern lin3ya0_z_w48_fast.table,lin3ya3_z_xe2_num.thirdT,lin3ya0_z_w48_fast.getE,lin3ya3_z_xe2_num.upT in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_xe2_num_thirdT q_w48_fast_getE q_xe2_num_upT) in exact r end).
Lemma q_xs4_reg_tailT_ok {wdt:lin3ya0_width.Width} (k z : nat) (X U2 : BinNums.Z) (f2 : lin3f27_link.front) (rows : list (prod BinNums.Z lin3xe2_num.rkind)) : q_xs4_reg_tailT k z X U2 f2 rows=lin3ya3_z_xs4_reg.tailT k z X U2 f2 rows.
Proof. unfold q_xs4_reg_tailT,lin3ya3_z_xs4_reg.tailT. cbv zeta. destruct rows as [|[U3 k3] us];[reflexivity|]. rewrite !q_w48_fast_table_ok,!q_w48_fast_getE_ok,q_xe2_num_thirdT_ok. rewrite (q_xe2_num_upT_ok _ _ _ _ (q_w48_fast_getE_ok _ _ _)). reflexivity. Qed.
