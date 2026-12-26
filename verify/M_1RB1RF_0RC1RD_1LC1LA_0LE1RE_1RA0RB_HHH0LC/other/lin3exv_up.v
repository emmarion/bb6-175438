From L3 Require lin3exv_law lin3exv_rows lin3exv_edge lin3exv_dates.
From L3 Require lin3xi2_spent lin3w48_c_w17_two lin3w48_c_w18_two lin3w48_c_w12_level lin3w48_c_w17_rest lin3w48_fast lin3w12_guards lin3w12_rowg lin3i48_shape lin3i49_final lin3e572_real lin3e572_depth lin3f10_guard lin3f27_link lin3e11_dom lin3e227_upper lin3e27_geo lin3e305_room lin3e309_factors lin3e318_ratio lin3e38_lvl lin3e39_inst lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e437_six lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e573_order lin3e596_price lin3e653_find lin3e653_start lin3e659_bound lin3e772_index lin3e774_residue lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3h78_wide lin3i23_rows lin3i43_cut lin3w07_sharp lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_pow.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e653_start lin3e570_row.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_find lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e318_ratio lin3e555_order lin3e573_order lin3e653_find lin3e38_lvl lin3e40_w4 lin3e305_room lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_pow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lamT kapT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR tollL Z.pow.
Local Transparent cR base_power.
Local Opaque cR base_power.
Local Open Scope nat_scope.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
(* lin3exv_up (work/lin3exv/gen.py): lin3xi2_num.three_up with the boolean zeroT k 1 replaced by the fact that marker 0 is saved. *)
Theorem three_upS k z X U2 U3 U4 us : 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (horizonX k)=U2 -> lin3w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 0<lin3e659_bound.wideMarker (lin3e41_fin.d4K k 0 0 0) (lin3e566_law.thirdValue k 0) (lin3e565_tail.thirdLength (horizonX k)) ->
 horizonY k<lin3e565_tail.thirdLength (horizonX k) /\ lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (S (lin3e565_tail.thirdLength (horizonX k))) /\
 forall fr,freeAt 11 (lin3xi2_spent.thirdZ k) (fr,3) (frontOf (slotOf U3),3).
Proof.
 intros K Kz EX E2 T Zu.
 assert (Lo2:(9<=U2)%Z) by (eapply lin3w48_c_w17_rest.parts;eassumption).
 pose proof (lin3w48_c_w17_rest.third_facts k z X U2 U3 U4 us) as TF.
 repeat match type of TF with ?A -> _ => specialize (TF ltac:(assumption)) end. destruct TF as (V3 & J & N9 & Big & Pd & Ma & _).
 split;[exact J|]. split.
 { unfold lin3i48_shape.cutOK. right. rewrite (lin3i49_final.third_base k K). exact Pd. }
 intro fr. unfold lin3xi2_spent.thirdZ. cbv zeta. rewrite (lin3i49_final.third_base k K).
 destruct (lin3w48_c_w12_level.slot_at _ _ V3 N9) as (Sl & Es).
 pose proof (lin3w48_c_w12_level.length_at _ _ E2 ltac:(lia)) as EL.
 refine (lin3xi2_spent.three_free k 11 fr _ _ K ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Sl Es J ltac:(lia) Pd Ma _).
 exact Zu.
Qed.
