(* lin3xm2_fastgen (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xk0_kid.kidL, lin3xi2_reg.zeroLevelT, lin3xi3_level.collSF.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  20 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_kid.
From L3 Require lin3ex6u_base.
From L3 Require lin3w48_c_w11_tests.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_c_w17_two.
From L3 Require lin3w48_c_w18_two.
From L3 Require lin3w48_c_y01g_num.
From L3 Require lin3w48_fast.
From L3 Require lin3w48_pow.
From L3 Require lin3xe1_wire.
From L3 Require lin3xg0_reg.
From L3 Require lin3xg3_level.
From L3 Require lin3xh1_reg.
From L3 Require lin3xi2_face.
From L3 Require lin3xi2_gone.
From L3 Require lin3xi2_num.
From L3 Require lin3xi2_pass.
From L3 Require lin3xi2_reg.
From L3 Require lin3xi3_level.
From L3 Require lin3xk0_kid.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From L3 Require lin3y04_switch.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_line.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xk0_fast.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xk0_kid_kidYL := ltac:(let b:=eval cbv delta [lin3xk0_kid.kidYL] in lin3xk0_kid.kidYL in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_gapT) in exact r end).
Lemma q_xk0_kid_kidYL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xk0_kid_kidYL n0 z r=lin3xk0_kid.kidYL n0 z r.
Proof. unfold q_xk0_kid_kidYL,lin3xk0_kid.kidYL. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_gap_gapT_ok). Qed.
Definition q_xk0_kid_kidOL := ltac:(let b:=eval cbv delta [lin3xk0_kid.kidOL] in lin3xk0_kid.kidOL in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_ogapT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma q_xk0_kid_kidOL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xk0_kid_kidOL n0 z r=lin3xk0_kid.kidOL n0 z r.
Proof. unfold q_xk0_kid_kidOL,lin3xk0_kid.kidOL. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_gap_ogapT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition q_xk0_kid_kidHL := ltac:(let b:=eval cbv delta [lin3xk0_kid.kidHL] in lin3xk0_kid.kidHL in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_ogapT) in exact r end).
Lemma q_xk0_kid_kidHL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xk0_kid_kidHL n0 z r=lin3xk0_kid.kidHL n0 z r.
Proof. unfold q_xk0_kid_kidHL,lin3xk0_kid.kidHL. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_gap_ogapT_ok). Qed.
Definition q_xk0_kid_kidL := ltac:(let b:=eval cbv delta [lin3xk0_kid.kidL] in lin3xk0_kid.kidL in let b:=eval pattern lin3xk0_kid.kidXL,lin3xk0_kid.kidYL,lin3xk0_kid.kidOL,lin3xk0_kid.kidHL in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_xk0_kid_kidXL q_xk0_kid_kidYL q_xk0_kid_kidOL q_xk0_kid_kidHL) in exact r end).
Lemma q_xk0_kid_kidL_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xk0_kid_kidL n0 z r=lin3xk0_kid.kidL n0 z r.
Proof. unfold q_xk0_kid_kidL,lin3xk0_kid.kidL. cbv zeta. eqs ltac:(rewrite ?q_xk0_kid_kidXL_ok,?q_xk0_kid_kidYL_ok,?q_xk0_kid_kidOL_ok,?q_xk0_kid_kidHL_ok). Qed.
Definition q_xi2_reg_stopZ := ltac:(let b:=eval cbv delta [lin3xi2_reg.stopZ] in lin3xi2_reg.stopZ in let b:=eval pattern lin3xg0_reg.gapT4,lin3y03_num.stopT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xg0_reg_gapT4 q_y03_num_stopT) in exact r end).
Lemma q_xi2_reg_stopZ_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xi2_reg_stopZ n0 z r=lin3xi2_reg.stopZ n0 z r.
Proof. unfold q_xi2_reg_stopZ,lin3xi2_reg.stopZ. cbv zeta. eqs ltac:(rewrite ?q_xg0_reg_gapT4_ok,?q_y03_num_stopT_ok). Qed.
Definition q_w48_c_w11_tests_safeT := ltac:(let b:=eval cbv delta [lin3w48_c_w11_tests.safeT] in lin3w48_c_w11_tests.safeT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w11_tests_safeT_ok (k j : nat) (H X : BinNums.Z) : q_w48_c_w11_tests_safeT k j H X=lin3w48_c_w11_tests.safeT k j H X.
Proof. unfold q_w48_c_w11_tests_safeT,lin3w48_c_w11_tests.safeT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_w48_c_w18_two_over3T := ltac:(let b:=eval cbv delta [lin3w48_c_w18_two.over3T] in lin3w48_c_w18_two.over3T in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.topU,lin3w48_pow.mulD,lin3w48_c_w11_tests.gD,lin3w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_c_w18_two_over3T_ok (k j : nat) (U I X : BinNums.Z) : q_w48_c_w18_two_over3T k j U I X=lin3w48_c_w18_two.over3T k j U I X.
Proof. unfold q_w48_c_w18_two_over3T,lin3w48_c_w18_two.over3T. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_topU_ok,?mulDq_ok,?q_w48_c_w11_tests_gD_ok,?q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_c_w17_two_underT := ltac:(let b:=eval cbv delta [lin3w48_c_w17_two.underT] in lin3w48_c_w17_two.underT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w17_two_underT_ok (k j : nat) (U I X : BinNums.Z) : q_w48_c_w17_two_underT k j U I X=lin3w48_c_w17_two.underT k j U I X.
Proof. unfold q_w48_c_w17_two_underT,lin3w48_c_w17_two.underT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_num_cap5T := ltac:(let b:=eval cbv delta [lin3xi2_num.cap5T] in lin3xi2_num.cap5T in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xi2_num_cap5T_ok (k j : nat) (U I X : BinNums.Z) : q_xi2_num_cap5T k j U I X=lin3xi2_num.cap5T k j U I X.
Proof. unfold q_xi2_num_cap5T,lin3xi2_num.cap5T. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_w48_c_w11_tests_highT := ltac:(let b:=eval cbv delta [lin3w48_c_w11_tests.highT] in lin3w48_c_w11_tests.highT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.topU,lin3w48_pow.mulD,lin3w48_c_w11_tests.gD,lin3w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_c_w11_tests_highT_ok (k j : nat) (U I X : BinNums.Z) : q_w48_c_w11_tests_highT k j U I X=lin3w48_c_w11_tests.highT k j U I X.
Proof. unfold q_w48_c_w11_tests_highT,lin3w48_c_w11_tests.highT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_topU_ok,?mulDq_ok,?q_w48_c_w11_tests_gD_ok,?q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_c_w11_tests_zeroT := ltac:(let b:=eval cbv delta [lin3w48_c_w11_tests.zeroT] in lin3w48_c_w11_tests.zeroT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3w48_c_w11_tests.lxU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_w48_c_w11_tests_lxU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w11_tests_zeroT_ok (k j : nat) (U X : BinNums.Z) : q_w48_c_w11_tests_zeroT k j U X=lin3w48_c_w11_tests.zeroT k j U X.
Proof. unfold q_w48_c_w11_tests_zeroT,lin3w48_c_w11_tests.zeroT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok,?q_w48_c_w11_tests_lxU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_num_zeroRowT := ltac:(let b:=eval cbv delta [lin3xi2_num.zeroRowT] in lin3xi2_num.zeroRowT in let b:=eval pattern lin3w48_c_w11_tests.safeT,lin3w48_c_w18_two.over3T,lin3w48_c_w17_two.underT,lin3xi2_num.cap5T,lin3w48_c_w11_tests.highT,lin3w48_c_w11_tests.zeroT in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_w11_tests_safeT q_w48_c_w18_two_over3T q_w48_c_w17_two_underT q_xi2_num_cap5T q_w48_c_w11_tests_highT q_w48_c_w11_tests_zeroT) in exact r end).
Lemma q_xi2_num_zeroRowT_ok (k : nat) (U M X : BinNums.Z) : q_xi2_num_zeroRowT k U M X=lin3xi2_num.zeroRowT k U M X.
Proof. unfold q_xi2_num_zeroRowT,lin3xi2_num.zeroRowT. cbv zeta. rewrite (q_w48_c_w11_tests_safeT_ok k 0 (U-1) X),(q_w48_c_w18_two_over3T_ok k 0 U (U/2) X),(q_w48_c_w17_two_underT_ok k 0 U (U/2) X),(q_xi2_num_cap5T_ok k 0 U (U/2) X),(q_w48_c_w11_tests_highT_ok k 0 (U+1) ((U+1)/2) X),(q_w48_c_w11_tests_highT_ok k 0 (U+1) ((U+1)/2-2) X),(q_w48_c_w11_tests_zeroT_ok k 0 (M-1) X). reflexivity. Qed.
Definition q_xi2_gone_apT := ltac:(let b:=eval cbv delta [lin3xi2_gone.apT] in lin3xi2_gone.apT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.topU,lin3w48_pow.mulD,lin3w48_c_w11_tests.gD,lin3w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_xi2_gone_apT_ok (k j : nat) (U I X : BinNums.Z) : q_xi2_gone_apT k j U I X=lin3xi2_gone.apT k j U I X.
Proof. unfold q_xi2_gone_apT,lin3xi2_gone.apT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_topU_ok,?mulDq_ok,?q_w48_c_w11_tests_gD_ok,?q_w48_c_w11_tests_kL_ok). Qed.
Definition q_xi2_gone_cap64T := ltac:(let b:=eval cbv delta [lin3xi2_gone.cap64T] in lin3xi2_gone.cap64T in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.gU,lin3w48_c_w11_tests.kU,lin3w48_pow.mulD,lin3w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xi2_gone_cap64T_ok (k j : nat) (U I X : BinNums.Z) : q_xi2_gone_cap64T k j U I X=lin3xi2_gone.cap64T k j U I X.
Proof. unfold q_xi2_gone_cap64T,lin3xi2_gone.cap64T. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_w11_tests_gU_ok,?q_w48_c_w11_tests_kU_ok,?mulDq_ok,?q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_gone_goneT := ltac:(let b:=eval cbv delta [lin3xi2_gone.goneT] in lin3xi2_gone.goneT in let b:=eval pattern lin3xi2_gone.apT,lin3xi2_gone.cap64T,lin3xi2_num.cap5T in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_gone_apT q_xi2_gone_cap64T q_xi2_num_cap5T) in exact r end).
Lemma q_xi2_gone_goneT_ok (k : nat) (H X : BinNums.Z) : q_xi2_gone_goneT k H X=lin3xi2_gone.goneT k H X.
Proof. unfold q_xi2_gone_goneT,lin3xi2_gone.goneT. cbv zeta. rewrite (q_xi2_gone_apT_ok k 1 H 0 X),(q_xi2_gone_cap64T_ok k 1 H 0 X),(q_xi2_num_cap5T_ok k 1 (H-1) 0 X),(q_xi2_num_cap5T_ok k 1 (H-1) 1 X). reflexivity. Qed.
Definition q_xi2_face_threeOK := ltac:(let b:=eval cbv delta [lin3xi2_face.threeOK] in lin3xi2_face.threeOK in let b:=eval pattern lin3xi2_gone.goneT,lin3w48_c_w11_tests.zeroT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xi2_gone_goneT q_w48_c_w11_tests_zeroT) in exact r end).
Lemma q_xi2_face_threeOK_ok (k : nat) (U2 X : BinNums.Z) : q_xi2_face_threeOK k U2 X=lin3xi2_face.threeOK k U2 X.
Proof. unfold q_xi2_face_threeOK,lin3xi2_face.threeOK. cbv zeta. eqs ltac:(rewrite ?q_xi2_gone_goneT_ok,?q_w48_c_w11_tests_zeroT_ok). Qed.
Definition q_xi2_reg_rowZ := ltac:(let b:=eval cbv delta [lin3xi2_reg.rowZ] in lin3xi2_reg.rowZ in let b:=eval pattern lin3xi2_num.zeroRowT,lin3xi2_face.threeOK,lin3w48_fast.restF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_num_zeroRowT q_xi2_face_threeOK q_w48_fast_restF) in exact r end).
Lemma q_xi2_reg_rowZ_ok (k z : nat) (r : lin3y03_level.RegLevel) : q_xi2_reg_rowZ k z r=lin3xi2_reg.rowZ k z r.
Proof. unfold q_xi2_reg_rowZ,lin3xi2_reg.rowZ. cbv zeta. eqs ltac:(rewrite ?q_xi2_num_zeroRowT_ok,?q_xi2_face_threeOK_ok,?q_w48_fast_restF_ok). Qed.
Definition q_xi2_reg_zeroLevelT := ltac:(let b:=eval cbv delta [lin3xi2_reg.zeroLevelT] in lin3xi2_reg.zeroLevelT in let b:=eval pattern lin3xi2_reg.stopZ,lin3y03_num.rootT,lin3xi2_reg.rowZ in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_reg_stopZ q_y03_num_rootT q_xi2_reg_rowZ) in exact r end).
Lemma q_xi2_reg_zeroLevelT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xi2_reg_zeroLevelT n0 z r=lin3xi2_reg.zeroLevelT n0 z r.
Proof. unfold q_xi2_reg_zeroLevelT,lin3xi2_reg.zeroLevelT. cbv zeta. eqs ltac:(rewrite ?q_xi2_reg_stopZ_ok,?q_y03_num_rootT_ok,?q_xi2_reg_rowZ_ok). Qed.
Definition q_xi3_level_collT := ltac:(let b:=eval cbv delta [lin3xi3_level.collT] in lin3xi3_level.collT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_xi3_level_collT_ok (k : nat) (Q : BinNums.Z) : q_xi3_level_collT k Q=lin3xi3_level.collT k Q.
Proof. unfold q_xi3_level_collT,lin3xi3_level.collT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_xi3_level_collSF := ltac:(let b:=eval cbv delta [lin3xi3_level.collSF] in lin3xi3_level.collSF in let b:=eval pattern lin3xi3_level.collT,lin3xg3_level.baseSF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xi3_level_collT q_xg3_level_baseSF) in exact r end).
Lemma q_xi3_level_collSF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xi3_level_collSF N r=lin3xi3_level.collSF N r.
Proof. unfold q_xi3_level_collSF,lin3xi3_level.collSF. cbv zeta. eqs ltac:(rewrite ?q_xi3_level_collT_ok,?q_xg3_level_baseSF_ok). Qed.
