(* lin3ya0_z_xm2_fastgen: lin3xm2_fastgen, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_kid lin3ya0_z_ex4_kid.
From L3 Require lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests.
From L3 Require lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts.
From L3 Require lin3w48_c_w17_two lin3ya0_z_w48_c_w17_two.
From L3 Require lin3w48_c_w18_two lin3ya0_z_w48_c_w18_two.
From L3 Require lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require lin3xe1_wire.
From L3 Require lin3xg0_reg lin3ya0_z_xg0_reg.
From L3 Require lin3xg3_level lin3ya0_z_xg3_level.
From L3 Require lin3xh1_reg lin3ya0_z_xh1_reg.
From L3 Require lin3xi2_face lin3ya0_z_xi2_face.
From L3 Require lin3xi2_gone lin3ya0_z_xi2_gone.
From L3 Require lin3xi2_num lin3ya0_z_xi2_num.
From L3 Require lin3xi2_pass lin3xs6_z_xi2_pass.
From L3 Require lin3xi2_reg lin3ya0_z_xi2_reg.
From L3 Require lin3xi3_level lin3ya0_z_xi3_level.
From L3 Require lin3xk0_kid lin3ya0_z_xk0_kid.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap lin3ya0_z_y03_gap.
From L3 Require lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3y03_num lin3ya0_z_y03_num.
From L3 Require lin3y04_switch.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_line lin3ya0_z_xg8_line.
From L3 Require Import lin3xg8_more lin3ya0_z_xg8_more.
From L3 Require Import lin3xg8_pow lin3ya0_z_xg8_pow.
From L3 Require Import lin3xg8_reg lin3ya0_z_xg8_reg.
From L3 Require Import lin3xk0_fast lin3ya0_z_xk0_fast.
From L3 Require Import lin3xg8_tac.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xm2_fastgen.
Local Open Scope Z_scope.
Definition q_xk0_kid_kidYL {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xk0_kid.kidYL] in lin3ya0_z_xk0_kid.kidYL in let b:=eval pattern lin3ya0_z_y03_level.commonT,lin3ya0_z_y03_gap.gapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_gapT) in exact r end).
Lemma q_xk0_kid_kidYL_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xk0_kid_kidYL n0 z r=lin3ya0_z_xk0_kid.kidYL n0 z r.
Proof. unfold q_xk0_kid_kidYL,lin3ya0_z_xk0_kid.kidYL. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_level_commonT @q_y03_level_commonT_ok;lin3ya0_width.swap @q_y03_gap_gapT @q_y03_gap_gapT_ok). Qed.
Definition q_xk0_kid_kidOL {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xk0_kid.kidOL] in lin3ya0_z_xk0_kid.kidOL in let b:=eval pattern lin3ya0_z_y03_level.commonT,lin3ya0_z_y03_gap.ogapT,lin3ya0_z_w48_fast.cutE,lin3ya0_z_w48_fast.direct in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_ogapT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma q_xk0_kid_kidOL_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xk0_kid_kidOL n0 z r=lin3ya0_z_xk0_kid.kidOL n0 z r.
Proof. unfold q_xk0_kid_kidOL,lin3ya0_z_xk0_kid.kidOL. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_level_commonT @q_y03_level_commonT_ok;lin3ya0_width.swap @q_y03_gap_ogapT @q_y03_gap_ogapT_ok;lin3ya0_width.swap @q_w48_fast_cutE @q_w48_fast_cutE_ok;lin3ya0_width.swap @q_w48_fast_direct @q_w48_fast_direct_ok). Qed.
Definition q_xk0_kid_kidHL {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xk0_kid.kidHL] in lin3ya0_z_xk0_kid.kidHL in let b:=eval pattern lin3ya0_z_y03_level.commonT,lin3ya0_z_y03_gap.ogapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_ogapT) in exact r end).
Lemma q_xk0_kid_kidHL_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xk0_kid_kidHL n0 z r=lin3ya0_z_xk0_kid.kidHL n0 z r.
Proof. unfold q_xk0_kid_kidHL,lin3ya0_z_xk0_kid.kidHL. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_level_commonT @q_y03_level_commonT_ok;lin3ya0_width.swap @q_y03_gap_ogapT @q_y03_gap_ogapT_ok). Qed.
Definition q_xk0_kid_kidL {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xk0_kid.kidL] in lin3ya0_z_xk0_kid.kidL in let b:=eval pattern lin3ya0_z_xk0_kid.kidXL,lin3ya0_z_xk0_kid.kidYL,lin3ya0_z_xk0_kid.kidOL,lin3ya0_z_xk0_kid.kidHL in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_xk0_kid_kidXL q_xk0_kid_kidYL q_xk0_kid_kidOL q_xk0_kid_kidHL) in exact r end).
Lemma q_xk0_kid_kidL_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xk0_kid_kidL n0 z r=lin3ya0_z_xk0_kid.kidL n0 z r.
Proof. unfold q_xk0_kid_kidL,lin3ya0_z_xk0_kid.kidL. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xk0_kid_kidXL @q_xk0_kid_kidXL_ok;lin3ya0_width.swap @q_xk0_kid_kidYL @q_xk0_kid_kidYL_ok;lin3ya0_width.swap @q_xk0_kid_kidOL @q_xk0_kid_kidOL_ok;lin3ya0_width.swap @q_xk0_kid_kidHL @q_xk0_kid_kidHL_ok). Qed.
Definition q_xi2_reg_stopZ {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_reg.stopZ] in lin3ya0_z_xi2_reg.stopZ in let b:=eval pattern lin3ya0_z_xg0_reg.gapT4,lin3ya0_z_y03_num.stopT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xg0_reg_gapT4 q_y03_num_stopT) in exact r end).
Lemma q_xi2_reg_stopZ_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xi2_reg_stopZ n0 z r=lin3ya0_z_xi2_reg.stopZ n0 z r.
Proof. unfold q_xi2_reg_stopZ,lin3ya0_z_xi2_reg.stopZ. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xg0_reg_gapT4 @q_xg0_reg_gapT4_ok;lin3ya0_width.swap @q_y03_num_stopT @q_y03_num_stopT_ok). Qed.
Definition q_w48_c_w11_tests_safeT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w11_tests.safeT] in lin3ya0_z_w48_c_w11_tests.safeT in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w11_tests_safeT_ok {wdt:lin3ya0_width.Width} (k j : nat) (H X : BinNums.Z) : q_w48_c_w11_tests_safeT k j H X=lin3ya0_z_w48_c_w11_tests.safeT k j H X.
Proof. unfold q_w48_c_w11_tests_safeT,lin3ya0_z_w48_c_w11_tests.safeT. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gU @q_w48_c_w11_tests_gU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_w48_c_w18_two_over3T {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w18_two.over3T] in lin3ya0_z_w48_c_w18_two.over3T in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.topU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.gD,lin3ya0_z_w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_c_w18_two_over3T_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_w48_c_w18_two_over3T k j U I X=lin3ya0_z_w48_c_w18_two.over3T k j U I X.
Proof. unfold q_w48_c_w18_two_over3T,lin3ya0_z_w48_c_w18_two.over3T. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topU @q_w48_c_w11_tests_topU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gD @q_w48_c_w11_tests_gD_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kL @q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_c_w17_two_underT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w17_two.underT] in lin3ya0_z_w48_c_w17_two.underT in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w17_two_underT_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_w48_c_w17_two_underT k j U I X=lin3ya0_z_w48_c_w17_two.underT k j U I X.
Proof. unfold q_w48_c_w17_two_underT,lin3ya0_z_w48_c_w17_two.underT. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gU @q_w48_c_w11_tests_gU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_num_cap5T {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_num.cap5T] in lin3ya0_z_xi2_num.cap5T in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xi2_num_cap5T_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_xi2_num_cap5T k j U I X=lin3ya0_z_xi2_num.cap5T k j U I X.
Proof. unfold q_xi2_num_cap5T,lin3ya0_z_xi2_num.cap5T. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gU @q_w48_c_w11_tests_gU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_w48_c_w11_tests_highT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w11_tests.highT] in lin3ya0_z_w48_c_w11_tests.highT in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.topU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.gD,lin3ya0_z_w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_c_w11_tests_highT_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_w48_c_w11_tests_highT k j U I X=lin3ya0_z_w48_c_w11_tests.highT k j U I X.
Proof. unfold q_w48_c_w11_tests_highT,lin3ya0_z_w48_c_w11_tests.highT. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topU @q_w48_c_w11_tests_topU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gD @q_w48_c_w11_tests_gD_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kL @q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_c_w11_tests_zeroT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_w48_c_w11_tests.zeroT] in lin3ya0_z_w48_c_w11_tests.zeroT in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3ya0_z_w48_c_w11_tests.lxU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_w48_c_w11_tests_lxU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_w48_c_w11_tests_zeroT_ok {wdt:lin3ya0_width.Width} (k j : nat) (U X : BinNums.Z) : q_w48_c_w11_tests_zeroT k j U X=lin3ya0_z_w48_c_w11_tests.zeroT k j U X.
Proof. unfold q_w48_c_w11_tests_zeroT,lin3ya0_z_w48_c_w11_tests.zeroT. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @zpUq @zpUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_lxU @q_w48_c_w11_tests_lxU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_num_zeroRowT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_num.zeroRowT] in lin3ya0_z_xi2_num.zeroRowT in let b:=eval pattern lin3ya0_z_w48_c_w11_tests.safeT,lin3ya0_z_w48_c_w18_two.over3T,lin3ya0_z_w48_c_w17_two.underT,lin3ya0_z_xi2_num.cap5T,lin3ya0_z_w48_c_w11_tests.highT,lin3ya0_z_w48_c_w11_tests.zeroT in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_w11_tests_safeT q_w48_c_w18_two_over3T q_w48_c_w17_two_underT q_xi2_num_cap5T q_w48_c_w11_tests_highT q_w48_c_w11_tests_zeroT) in exact r end).
Lemma q_xi2_num_zeroRowT_ok {wdt:lin3ya0_width.Width} (k : nat) (U M X : BinNums.Z) : q_xi2_num_zeroRowT k U M X=lin3ya0_z_xi2_num.zeroRowT k U M X.
Proof. unfold q_xi2_num_zeroRowT,lin3ya0_z_xi2_num.zeroRowT. cbv zeta. rewrite (q_w48_c_w11_tests_safeT_ok k 0 (U-1) X),(q_w48_c_w18_two_over3T_ok k 0 U (U/2) X),(q_w48_c_w17_two_underT_ok k 0 U (U/2) X),(q_xi2_num_cap5T_ok k 0 U (U/2) X),(q_w48_c_w11_tests_highT_ok k 0 (U+1) ((U+1)/2) X),(q_w48_c_w11_tests_highT_ok k 0 (U+1) ((U+1)/2-2) X),(q_w48_c_w11_tests_zeroT_ok k 0 (M-1) X). reflexivity. Qed.
Definition q_xi2_gone_apT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_gone.apT] in lin3ya0_z_xi2_gone.apT in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.topU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.gD,lin3ya0_z_w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_topU mulDq q_w48_c_w11_tests_gD q_w48_c_w11_tests_kL) in exact r end).
Lemma q_xi2_gone_apT_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_xi2_gone_apT k j U I X=lin3ya0_z_xi2_gone.apT k j U I X.
Proof. unfold q_xi2_gone_apT,lin3ya0_z_xi2_gone.apT. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topU @q_w48_c_w11_tests_topU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gD @q_w48_c_w11_tests_gD_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kL @q_w48_c_w11_tests_kL_ok). Qed.
Definition q_xi2_gone_cap64T {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_gone.cap64T] in lin3ya0_z_xi2_gone.cap64T in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma q_xi2_gone_cap64T_ok {wdt:lin3ya0_width.Width} (k j : nat) (U I X : BinNums.Z) : q_xi2_gone_cap64T k j U I X=lin3ya0_z_xi2_gone.cap64T k j U I X.
Proof. unfold q_xi2_gone_cap64T,lin3ya0_z_xi2_gone.cap64T. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_gU @q_w48_c_w11_tests_gU_ok;lin3ya0_width.swap @q_w48_c_w11_tests_kU @q_w48_c_w11_tests_kU_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_c_w11_tests_topD @q_w48_c_w11_tests_topD_ok). Qed.
Definition q_xi2_gone_goneT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_gone.goneT] in lin3ya0_z_xi2_gone.goneT in let b:=eval pattern lin3ya0_z_xi2_gone.apT,lin3ya0_z_xi2_gone.cap64T,lin3ya0_z_xi2_num.cap5T in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_gone_apT q_xi2_gone_cap64T q_xi2_num_cap5T) in exact r end).
Lemma q_xi2_gone_goneT_ok {wdt:lin3ya0_width.Width} (k : nat) (H X : BinNums.Z) : q_xi2_gone_goneT k H X=lin3ya0_z_xi2_gone.goneT k H X.
Proof. unfold q_xi2_gone_goneT,lin3ya0_z_xi2_gone.goneT. cbv zeta. rewrite (q_xi2_gone_apT_ok k 1 H 0 X),(q_xi2_gone_cap64T_ok k 1 H 0 X),(q_xi2_num_cap5T_ok k 1 (H-1) 0 X),(q_xi2_num_cap5T_ok k 1 (H-1) 1 X). reflexivity. Qed.
Definition q_xi2_face_threeOK {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_face.threeOK] in lin3ya0_z_xi2_face.threeOK in let b:=eval pattern lin3ya0_z_xi2_gone.goneT,lin3ya0_z_w48_c_w11_tests.zeroT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xi2_gone_goneT q_w48_c_w11_tests_zeroT) in exact r end).
Lemma q_xi2_face_threeOK_ok {wdt:lin3ya0_width.Width} (k : nat) (U2 X : BinNums.Z) : q_xi2_face_threeOK k U2 X=lin3ya0_z_xi2_face.threeOK k U2 X.
Proof. unfold q_xi2_face_threeOK,lin3ya0_z_xi2_face.threeOK. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xi2_gone_goneT @q_xi2_gone_goneT_ok;lin3ya0_width.swap @q_w48_c_w11_tests_zeroT @q_w48_c_w11_tests_zeroT_ok). Qed.
Definition q_xi2_reg_rowZ {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_reg.rowZ] in lin3ya0_z_xi2_reg.rowZ in let b:=eval pattern lin3ya0_z_xi2_num.zeroRowT,lin3ya0_z_xi2_face.threeOK,lin3ya0_z_w48_fast.restF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_num_zeroRowT q_xi2_face_threeOK q_w48_fast_restF) in exact r end).
Lemma q_xi2_reg_rowZ_ok {wdt:lin3ya0_width.Width} (k z : nat) (r : lin3y03_level.RegLevel) : q_xi2_reg_rowZ k z r=lin3ya0_z_xi2_reg.rowZ k z r.
Proof. unfold q_xi2_reg_rowZ,lin3ya0_z_xi2_reg.rowZ. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xi2_num_zeroRowT @q_xi2_num_zeroRowT_ok;lin3ya0_width.swap @q_xi2_face_threeOK @q_xi2_face_threeOK_ok;lin3ya0_width.swap @q_w48_fast_restF @q_w48_fast_restF_ok). Qed.
Definition q_xi2_reg_zeroLevelT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi2_reg.zeroLevelT] in lin3ya0_z_xi2_reg.zeroLevelT in let b:=eval pattern lin3ya0_z_xi2_reg.stopZ,lin3ya0_z_y03_num.rootT,lin3ya0_z_xi2_reg.rowZ in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi2_reg_stopZ q_y03_num_rootT q_xi2_reg_rowZ) in exact r end).
Lemma q_xi2_reg_zeroLevelT_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xi2_reg_zeroLevelT n0 z r=lin3ya0_z_xi2_reg.zeroLevelT n0 z r.
Proof. unfold q_xi2_reg_zeroLevelT,lin3ya0_z_xi2_reg.zeroLevelT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xi2_reg_stopZ @q_xi2_reg_stopZ_ok;lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xi2_reg_rowZ @q_xi2_reg_rowZ_ok). Qed.
Definition q_xi3_level_collT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi3_level.collT] in lin3ya0_z_xi3_level.collT in let b:=eval pattern lin3ya0_z_w48_c_y01g_num.underT,lin3ya0_z_w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_xi3_level_collT_ok {wdt:lin3ya0_width.Width} (k : nat) (Q : BinNums.Z) : q_xi3_level_collT k Q=lin3ya0_z_xi3_level.collT k Q.
Proof. unfold q_xi3_level_collT,lin3ya0_z_xi3_level.collT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_c_y01g_num_underT @q_w48_c_y01g_num_underT_ok;lin3ya0_width.swap @q_w48_c_y01g_num_overT @q_w48_c_y01g_num_overT_ok). Qed.
Definition q_xi3_level_collSF {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xi3_level.collSF] in lin3ya0_z_xi3_level.collSF in let b:=eval pattern lin3ya0_z_xi3_level.collT,lin3ya0_z_xg3_level.baseSF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xi3_level_collT q_xg3_level_baseSF) in exact r end).
Lemma q_xi3_level_collSF_ok {wdt:lin3ya0_width.Width} (N : nat) (r : lin3ex6u_base.LineLevel) : q_xi3_level_collSF N r=lin3ya0_z_xi3_level.collSF N r.
Proof. unfold q_xi3_level_collSF,lin3ya0_z_xi3_level.collSF. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xi3_level_collT @q_xi3_level_collT_ok;lin3ya0_width.swap @q_xg3_level_baseSF @q_xg3_level_baseSF_ok). Qed.
