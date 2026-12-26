(* lin3ya0_z_xi2_num: lin3xi2_num, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3xi2_spent lin3xs6_z_xi2_spent lin3w48_c_w17_two lin3ya0_z_w48_c_w17_two lin3w48_c_w18_two lin3ya0_z_w48_c_w18_two lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_fast lin3ya0_z_w48_fast lin3w12_guards lin3xs6_z_w12_guards lin3w12_rowg lin3xs6_z_w12_rowg lin3i48_shape lin3i49_final lin3e572_real lin3e572_depth lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3e11_dom lin3e227_upper lin3e27_geo lin3e305_room lin3e309_factors lin3e318_ratio lin3e38_lvl lin3e39_inst lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e437_six lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e573_order lin3e596_price lin3e653_find lin3e653_start lin3e659_bound lin3e772_index lin3e774_residue lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3h78_wide lin3i23_rows lin3i43_cut lin3xs6_z_i43_cut lin3w07_sharp lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
From L3 Require Import lin3e653_find.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e653_start lin3e570_row.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e786_switch lin3e83_law.
From L3 Require Import lin3e659_bound lin3e653_find.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
From L3 Require Import lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_find lin3e653_start.
From L3 Require Import lin3e318_ratio lin3e555_order lin3e573_order lin3e653_find lin3e38_lvl lin3e40_w4 lin3e305_room lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xi2_num.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt lin3e653_site.fourthAge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lamT kapT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR tollL Z.pow.
Definition cap5T (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (2,0) (mulU (gU j U I) (kU k j))) (mulD (11,0) (topD j X)).
Local Transparent cR base_power.
Theorem row_cap5 k j d r u i U I X : (7<=k)%nat -> isRow k j d r -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> cap5T k j U I X=true ->
 2*valueAt d r u i<=11*4^Z.of_nat (dP d).
Proof.
 intros K (D & El & Ek & Ep & Em) EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (gain_nn (lamT (S j)) u i (lamT_ge (S j))) as G0.
 assert (N:2*(gainAt (lamT (S j)) u i*KU k j)<=11*topN k j).
 { apply (leS_bounds _ _ _ _ (mulU_ok 2 _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ G0 K0) (lit_ub 2 0 ltac:(lia) ltac:(lia))
   (mulU_ok _ _ _ _ G0 K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb 11 0 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T). }
 pose proof (mass_up k j _ 2 11 K ltac:(lia) G0 N) as M.
 pose proof (lin3i43_cut.mass_at d r u i D L) as V. rewrite Em,El,Ek in V. rewrite <-V in M. unfold vL in M. rewrite Ep.
 pose proof (kap_all k (S j) ltac:(lia)) as Kp. pose proof (lamT_ge (S j)) as Lm.
 revert M Kp Lm. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j)))) (lamT (S j)) (kapT k (S j)). clear. intros x Y l kp M Kp Lm.
 assert (A:(l-1)*(2*x)<=(l-1)*(11*Y)) by lia. apply Z.mul_le_mono_pos_l in A;lia.
Qed.
Local Opaque cR base_power.
Local Open Scope nat_scope.
Definition zeroRowT k (U M X:Z) : bool :=
 (safeT k 0 (U-1) X && lin3ya0_z_w48_c_w18_two.over3T k 0 U (U/2) X && lin3ya0_z_w48_c_w17_two.underT k 0 U (U/2) X && cap5T k 0 U (U/2) X
  && highT k 0 (U+1) ((U+1)/2) X && highT k 0 (U+1) ((U+1)/2-2) X && zeroT k 0 (M-1) X
  && (U mod 4=?0) && (U+2<=?M) && (2*(16*Z.of_nat k+80)<=?U))%Z%bool.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Theorem zero_facts k X F U : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> zeroRowT k U (F+1) X=true ->
 Z.of_nat (horizonX k)=U /\ lin3xi2_spent.zeroTwo k /\ lin3e786_switch.secondToll k=false /\
 (15*chargeAt (dP (secondD k)) (rowPrice (secondD k) (initialUpper k) (horizonX k))<=352*4^Z.of_nat (dP (secondD k)))%Z.
Proof.
 intros K EX EF T. unfold zeroRowT in T. repeat rewrite Bool.andb_true_iff in T.
 destruct T as (((((((((T1 & T2) & T3) & TC) & T4) & T5) & T6) & T7) & T8) & T9).
 apply Z.eqb_eq in T7. apply Z.leb_le in T8. apply Z.leb_le in T9.
 assert (Eu:exists h,Z.of_nat (S h)=U) by (exists (Z.to_nat (U-1));lia). destruct Eu as (h & Eu).
 pose proof (row_second k K) as R. pose proof (half_le (S h)) as Hf. pose proof (half_le (S (S h))) as Hf2.
 assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,Eu;reflexivity).
 assert (E3:Z.of_nat (S (S h)/2)=((U+1)/2)%Z) by (rewrite Nat2Z.inj_div;f_equal;lia).
 assert (M2:S h mod 4=0) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,Eu;exact T7).
 assert (Q:4<=S (S h)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (lin3ya0_z_w48_c_w17_two.under_test k 0 (S h) (S h/2) _ _ X K EX Eu E2 Hf T3) as Un.
 destruct (lin3w48_c_w18_two.second_low3 k h K (safe_test k 0 h (U-1)%Z X K EX ltac:(lia) T1)
   (lin3ya0_z_w48_c_w18_two.over3_test k 0 (S h) (S h/2) _ _ X K EX Eu E2 Hf T2) Un) as (Hx & Toll & Cap & _ & _).
 destruct (lin3w48_c_w17_two.row_under k 0 _ _ (S h) (S h/2) K R Hf Un) as (Ch & _ & Tl).
 split;[rewrite Hx;exact Eu|]. unfold lin3xi2_spent.zeroTwo. cbv zeta. rewrite Hx.
 split;[|exact (conj Toll Ch)].
 split;[exact M2|]. split;[lia|]. split;[lia|]. split;[exact Tl|]. split;[exact Cap|]. split.
 { apply (row_paid k 0 _ _ (S (S h)) K R). exact (high_test k 0 (S (S h)) (S (S h)/2) (U+1)%Z ((U+1)/2)%Z X K EX ltac:(lia) E3 Hf2 T4). }
 split.
 { apply (row_back k 0 _ _ (S (S h)) (S (S h)/2-2) K R);[lia|].
   exact (high_test k 0 (S (S h)) (S (S h)/2-2) (U+1)%Z ((U+1)/2-2)%Z X K EX ltac:(lia) ltac:(rewrite <-E3;lia) ltac:(lia) T5). }
 split;[|exact (row_cap5 k 0 _ _ (S h) (S h/2) _ _ X K R EX Eu E2 Hf TC)].
 apply (row_wide k 0 _ _ (finalK k) K R);[lia|]. exact (zero_test k 0 (finalK k) (F+1-1)%Z X K EX ltac:(lia) T6).
Qed.
Local Notation freeAt := lin3xs6_z_w12_guards.freeAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Theorem three_up k z X U2 U3 U4 us : 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (horizonX k)=U2 -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 zeroT k 1 ((U2-9)/4)%Z X=true ->
 horizonY k<lin3e565_tail.thirdLength (horizonX k) /\ lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (S (lin3e565_tail.thirdLength (horizonX k))) /\
 forall fr,freeAt 11 (lin3xi2_spent.thirdZ k) (fr,3) (frontOf (slotOf U3),3).
Proof.
 intros K Kz EX E2 T Zu.
 assert (Lo2:(9<=U2)%Z) by (eapply lin3ya0_z_w48_c_w17_rest.parts;eassumption).
 pose proof (lin3ya0_z_w48_c_w17_rest.third_facts k z X U2 U3 U4 us) as TF.
 repeat match type of TF with ?A -> _ => specialize (TF ltac:(assumption)) end. destruct TF as (V3 & J & N9 & Big & Pd & Ma & _).
 split;[exact J|]. split.
 { unfold lin3i48_shape.cutOK. right. rewrite (lin3i49_final.third_base k K). exact Pd. }
 intro fr. unfold lin3xi2_spent.thirdZ. cbv zeta. rewrite (lin3i49_final.third_base k K).
 destruct (lin3w48_c_w12_level.slot_at _ _ V3 N9) as (Sl & Es).
 pose proof (lin3w48_c_w12_level.length_at _ _ E2 ltac:(lia)) as EL.
 refine (lin3xs6_z_xi2_spent.three_free k 11 fr _ _ K ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Sl Es J ltac:(lia) Pd Ma _).
 apply (row_wide k 1 _ _ _ K (row_third k K));[lia|]. exact (zero_test k 1 _ _ X K EX EL Zu).
Qed.
End WidthS.
