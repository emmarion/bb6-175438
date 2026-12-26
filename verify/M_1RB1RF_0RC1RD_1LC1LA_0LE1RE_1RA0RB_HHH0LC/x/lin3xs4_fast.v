(* lin3xs4_fast (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xs4_over.prodAny.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  16 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_pass.
From L3 Require lin3f27_link.
From L3 Require lin3w48_c_w12_level.
From L3 Require lin3w48_fast.
From L3 Require lin3w54_wfast.
From L3 Require lin3xd9_reg.
From L3 Require lin3xe0_reg.
From L3 Require lin3xe2_num.
From L3 Require lin3xe2_reg.
From L3 Require lin3xe6_odd.
From L3 Require lin3xf5_kid.
From L3 Require lin3xg0_reg.
From L3 Require lin3xh0_reg.
From L3 Require lin3xh1_reg.
From L3 Require lin3xi2_face.
From L3 Require lin3xi2_num.
From L3 Require lin3xi9_reg.
From L3 Require lin3xm8_reg.
From L3 Require lin3xp0_reg.
From L3 Require lin3xp1_reg.
From L3 Require lin3xp7_gone.
From L3 Require lin3xs4_over.
From L3 Require lin3xs4_reg.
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
From L3 Require Import lin3xp0_fastgen.
From L3 Require Import lin3xp1_fastgen.
From L3 Require Import lin3xp7_fastgen.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xs4_reg_goneStop := ltac:(let b:=eval cbv delta [lin3xs4_reg.goneStop] in lin3xs4_reg.goneStop in let b:=eval pattern lin3y03_num.stopT,lin3xf5_kid.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xf5_kid_overT) in exact r end).
Lemma q_xs4_reg_goneStop_ok (n0 : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : q_xs4_reg_goneStop n0 s Q=lin3xs4_reg.goneStop n0 s Q.
Proof. unfold q_xs4_reg_goneStop,lin3xs4_reg.goneStop. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_xf5_kid_overT_ok). Qed.
Definition q_xs4_reg_pinchStop := ltac:(let b:=eval cbv delta [lin3xs4_reg.pinchStop] in lin3xs4_reg.pinchStop in let b:=eval pattern lin3xm8_reg.twoLeanT,lin3xp0_reg.threeWideT,lin3xp1_reg.oneAnyT,lin3xi9_reg.shortS,lin3xg0_reg.gapT4 in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_xm8_reg_twoLeanT q_xp0_reg_threeWideT q_xp1_reg_oneAnyT q_xi9_reg_shortS q_xg0_reg_gapT4) in exact r end).
Lemma q_xs4_reg_pinchStop_ok (n0 : nat) (Q : BinNums.Z) : q_xs4_reg_pinchStop n0 Q=lin3xs4_reg.pinchStop n0 Q.
Proof. unfold q_xs4_reg_pinchStop,lin3xs4_reg.pinchStop. cbv zeta. eqs ltac:(rewrite ?q_xm8_reg_twoLeanT_ok,?q_xp0_reg_threeWideT_ok,?q_xp1_reg_oneAnyT_ok,?q_xi9_reg_shortS_ok,?q_xg0_reg_gapT4_ok). Qed.
Definition q_xs4_reg_foldStop := ltac:(let b:=eval cbv delta [lin3xs4_reg.foldStop] in lin3xs4_reg.foldStop in let b:=eval pattern lin3y03_num.stopT,lin3xp0_reg.threeWideT,lin3xi9_reg.shortS,lin3xd9_reg.mergeT,lin3xe0_reg.lateT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_xp0_reg_threeWideT q_xi9_reg_shortS q_xd9_reg_mergeT q_xe0_reg_lateT) in exact r end).
Lemma q_xs4_reg_foldStop_ok (n0 : nat) (Q : BinNums.Z) : q_xs4_reg_foldStop n0 Q=lin3xs4_reg.foldStop n0 Q.
Proof. unfold q_xs4_reg_foldStop,lin3xs4_reg.foldStop. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_xp0_reg_threeWideT_ok,?q_xi9_reg_shortS_ok,?q_xd9_reg_mergeT_ok,?q_xe0_reg_lateT_ok). Qed.
Definition q_xs4_reg_oneStop := ltac:(let b:=eval cbv delta [lin3xs4_reg.oneStop] in lin3xs4_reg.oneStop in let b:=eval pattern lin3xs4_reg.goneStop,lin3y03_num.stopT,lin3xs4_reg.pinchStop,lin3xs4_reg.foldStop in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_xs4_reg_goneStop q_y03_num_stopT q_xs4_reg_pinchStop q_xs4_reg_foldStop) in exact r end).
Lemma q_xs4_reg_oneStop_ok (n0 : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : q_xs4_reg_oneStop n0 s Q=lin3xs4_reg.oneStop n0 s Q.
Proof. unfold q_xs4_reg_oneStop,lin3xs4_reg.oneStop. cbv zeta. eqs ltac:(rewrite ?q_xs4_reg_goneStop_ok,?q_y03_num_stopT_ok,?q_xs4_reg_pinchStop_ok,?q_xs4_reg_foldStop_ok). Qed.
Definition q_xs4_reg_twoStop := ltac:(let b:=eval cbv delta [lin3xs4_reg.twoStop] in lin3xs4_reg.twoStop in let b:=eval pattern lin3y03_num.stopT,lin3y03_gap.liftT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_gap_liftT) in exact r end).
Lemma q_xs4_reg_twoStop_ok (n0 : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : q_xs4_reg_twoStop n0 s Q=lin3xs4_reg.twoStop n0 s Q.
Proof. unfold q_xs4_reg_twoStop,lin3xs4_reg.twoStop. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_gap_liftT_ok). Qed.
Definition q_xs4_reg_secT := ltac:(let b:=eval cbv delta [lin3xs4_reg.secT] in lin3xs4_reg.secT in let b:=eval pattern lin3w48_fast.cutE,lin3w48_fast.direct,lin3y03_level.oddF,lin3xe6_odd.oddAF,lin3w54_wfast.evenRowE,lin3y03_level.paidF in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_w48_fast_direct q_y03_level_oddF q_xe6_odd_oddAF q_w54_wfast_evenRowE q_y03_level_paidF) in exact r end).
Lemma q_xs4_reg_secT_ok (k : nat) (X F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xs4_reg_secT k X F U kd=lin3xs4_reg.secT k X F U kd.
Proof. unfold q_xs4_reg_secT,lin3xs4_reg.secT. cbv zeta. destruct kd;eqs ltac:(rewrite ?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok,?q_y03_level_oddF_ok,?q_xe6_odd_oddAF_ok,?q_w54_wfast_evenRowE_ok,?q_y03_level_paidF_ok). Qed.
Definition q_xs4_reg_occOne := ltac:(let b:=eval cbv delta [lin3xs4_reg.occOne] in lin3xs4_reg.occOne in let b:=eval pattern lin3xs4_reg.secT,lin3y03_num.rootT,lin3xh1_reg.rootW in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xs4_reg_secT q_y03_num_rootT q_xh1_reg_rootW) in exact r end).
Lemma q_xs4_reg_occOne_ok (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xs4_reg_occOne one k X r C F U kd=lin3xs4_reg.occOne one k X r C F U kd.
Proof. unfold q_xs4_reg_occOne,lin3xs4_reg.occOne. cbv zeta. destruct r;eqs ltac:(rewrite ?q_xs4_reg_secT_ok,?q_y03_num_rootT_ok,?q_xh1_reg_rootW_ok). Qed.
Definition q_xs4_reg_occThree := ltac:(let b:=eval cbv delta [lin3xs4_reg.occThree] in lin3xs4_reg.occThree in let b:=eval pattern lin3y03_num.rootT,lin3xs4_reg.secT,lin3w48_fast.cutE,lin3w48_fast.direct,lin3xp7_gone.goneTwoT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_rootT q_xs4_reg_secT q_w48_fast_cutE q_w48_fast_direct q_xp7_gone_goneTwoT) in exact r end).
Lemma q_xs4_reg_occThree_ok (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xs4_reg_occThree k X r C F U kd=lin3xs4_reg.occThree k X r C F U kd.
Proof. unfold q_xs4_reg_occThree,lin3xs4_reg.occThree. cbv zeta. destruct kd,r;eqs ltac:(rewrite ?q_y03_num_rootT_ok,?q_xs4_reg_secT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok,?q_xp7_gone_goneTwoT_ok). Qed.
Definition q_xs4_reg_occT := ltac:(let b:=eval cbv delta [lin3xs4_reg.occT] in lin3xs4_reg.occT in let b:=eval pattern lin3xs4_reg.occOne,lin3xs4_reg.occThree in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xs4_reg_occOne q_xs4_reg_occThree) in exact r end).
Lemma q_xs4_reg_occT_ok (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xs4_reg_occT one k X r C F U kd=lin3xs4_reg.occT one k X r C F U kd.
Proof. unfold q_xs4_reg_occT,lin3xs4_reg.occT. cbv zeta. eqs ltac:(rewrite ?q_xs4_reg_occOne_ok,?q_xs4_reg_occThree_ok). Qed.
Definition q_xs4_reg_headT := ltac:(let b:=eval cbv delta [lin3xs4_reg.headT] in lin3xs4_reg.headT in let b:=eval pattern lin3y03_num.rootT,lin3xs4_reg.secT,lin3xs4_reg.occT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_rootT q_xs4_reg_secT q_xs4_reg_occT) in exact r end).
Lemma q_xs4_reg_headT_ok (one : bool) (k : nat) (X : BinNums.Z) (r : lin3y03_num.rootKind) (C F U : BinNums.Z) (kd : lin3xs4_reg.secKind) : q_xs4_reg_headT one k X r C F U kd=lin3xs4_reg.headT one k X r C F U kd.
Proof. unfold q_xs4_reg_headT,lin3xs4_reg.headT. cbv zeta. idtac;eqs ltac:(rewrite ?q_y03_num_rootT_ok,?q_xs4_reg_secT_ok,?q_xs4_reg_occT_ok). Qed.
Definition q_xs4_reg_tailT := ltac:(let b:=eval cbv delta [lin3xs4_reg.tailT] in lin3xs4_reg.tailT in let b:=eval pattern lin3w48_fast.table,lin3xe2_num.thirdT,lin3w48_fast.getE,lin3xe2_num.upT in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_xe2_num_thirdT q_w48_fast_getE q_xe2_num_upT) in exact r end).
Lemma q_xs4_reg_tailT_ok (k z : nat) (X U2 : BinNums.Z) (f2 : lin3f27_link.front) (rows : list (prod BinNums.Z lin3xe2_num.rkind)) : q_xs4_reg_tailT k z X U2 f2 rows=lin3xs4_reg.tailT k z X U2 f2 rows.
Proof. unfold q_xs4_reg_tailT,lin3xs4_reg.tailT. cbv zeta. destruct rows as [|[U3 k3] us];[reflexivity|]. rewrite !q_w48_fast_table_ok,!q_w48_fast_getE_ok,q_xe2_num_thirdT_ok. rewrite (q_xe2_num_upT_ok _ _ _ _ (q_w48_fast_getE_ok _ _ _)). reflexivity. Qed.
Definition q_xs4_reg_zeroT2 := ltac:(let b:=eval cbv delta [lin3xs4_reg.zeroT2] in lin3xs4_reg.zeroT2 in let b:=eval pattern lin3xi2_num.zeroRowT,lin3xi2_face.threeOK,lin3w48_fast.restF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_num_zeroRowT q_xi2_face_threeOK q_w48_fast_restF) in exact r end).
Lemma q_xs4_reg_zeroT2_ok (k z : nat) (X F U2 : BinNums.Z) (rows : list (prod BinNums.Z lin3xe2_num.rkind)) : q_xs4_reg_zeroT2 k z X F U2 rows=lin3xs4_reg.zeroT2 k z X F U2 rows.
Proof. unfold q_xs4_reg_zeroT2,lin3xs4_reg.zeroT2. cbv zeta. eqs ltac:(rewrite ?q_xi2_num_zeroRowT_ok,?q_xi2_face_threeOK_ok,?q_w48_fast_restF_ok). Qed.
Definition q_xs4_reg_zeroPart := ltac:(let b:=eval cbv delta [lin3xs4_reg.zeroPart] in lin3xs4_reg.zeroPart in let b:=eval pattern lin3y03_num.rootT,lin3xs4_reg.zeroT2 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_rootT q_xs4_reg_zeroT2) in exact r end).
Lemma q_xs4_reg_zeroPart_ok (k z : nat) (X F : BinNums.Z) (t : lin3xs4_reg.ProdLevel) : q_xs4_reg_zeroPart k z X F t=lin3xs4_reg.zeroPart k z X F t.
Proof. unfold q_xs4_reg_zeroPart,lin3xs4_reg.zeroPart. cbv zeta. eqs ltac:(rewrite ?q_y03_num_rootT_ok,?q_xs4_reg_zeroT2_ok). Qed.
Definition q_xs4_reg_partsT := ltac:(let b:=eval cbv delta [lin3xs4_reg.partsT] in lin3xs4_reg.partsT in let b:=eval pattern lin3xs4_reg.headT,lin3xs4_reg.tailT,lin3xs4_reg.zeroPart in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xs4_reg_headT q_xs4_reg_tailT q_xs4_reg_zeroPart) in exact r end).
Lemma q_xs4_reg_partsT_ok (n0 z : nat) (one : bool) (t : lin3xs4_reg.ProdLevel) : q_xs4_reg_partsT n0 z one t=lin3xs4_reg.partsT n0 z one t.
Proof. unfold q_xs4_reg_partsT,lin3xs4_reg.partsT. cbv zeta. destruct (snd (lin3xs4_reg.pTwo t));eqs ltac:(rewrite ?q_xs4_reg_headT_ok,?q_xs4_reg_tailT_ok,?q_xs4_reg_zeroPart_ok). Qed.
Definition q_xs4_reg_prodLevelT := ltac:(let b:=eval cbv delta [lin3xs4_reg.prodLevelT] in lin3xs4_reg.prodLevelT in let b:=eval pattern lin3xs4_reg.oneStop,lin3xs4_reg.twoStop,lin3xs4_reg.partsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xs4_reg_oneStop q_xs4_reg_twoStop q_xs4_reg_partsT) in exact r end).
Lemma q_xs4_reg_prodLevelT_ok (n0 z : nat) (t : lin3xs4_reg.ProdLevel) : q_xs4_reg_prodLevelT n0 z t=lin3xs4_reg.prodLevelT n0 z t.
Proof. unfold q_xs4_reg_prodLevelT,lin3xs4_reg.prodLevelT. cbv zeta. eqs ltac:(rewrite ?q_xs4_reg_oneStop_ok,?q_xs4_reg_twoStop_ok,?q_xs4_reg_partsT_ok). Qed.
Definition q_xs4_over_prodAny := ltac:(let b:=eval cbv delta [lin3xs4_over.prodAny] in lin3xs4_over.prodAny in let b:=eval pattern lin3xs4_reg.prodLevelT in b in match b with ?G _ => let r:=eval cbv beta in (G q_xs4_reg_prodLevelT) in exact r end).
Lemma q_xs4_over_prodAny_ok (n0 z : nat) (t : lin3xh0_reg.anyLevel) : q_xs4_over_prodAny n0 z t=lin3xs4_over.prodAny n0 z t.
Proof. unfold q_xs4_over_prodAny,lin3xs4_over.prodAny. cbv zeta. destruct t;eqs ltac:(rewrite ?q_xs4_reg_prodLevelT_ok). Qed.
