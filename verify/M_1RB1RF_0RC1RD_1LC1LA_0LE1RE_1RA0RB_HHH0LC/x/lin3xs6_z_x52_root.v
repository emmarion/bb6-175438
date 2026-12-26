(* lin3xs6_z_x52_root: lin3x52_root WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x52_root. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e38_lvl lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e705_end lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e720_land lin3e729_caller lin3e729_slots lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_seed lin3e787_stop lin3e93_sweep lin3f01_guard lin3f01_site lin3f03_guard lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f18_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3f79_base lin3i06_rear lin3xs6_z_i06_rear lin3i22_rear lin3i24_link lin3xs6_z_i24_link lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v15_empty lin3xs6_z_v15_empty lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w07_pair lin3xs6_z_w07_pair lin3x04_heads lin3xs6_z_x04_heads lin3x04_site lin3x04_step lin3xs6_z_x04_step lin3x04_stop lin3xs6_z_x04_stop.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e695_law lin3e671_law lin3f18_sweep lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e786_switch lin3e720_land lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e729_slots lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e729_slots lin3e93_sweep.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f03_guard lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e787_seed lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3e695_law lin3f18_sweep lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e729_slots lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end lin3f18_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot lin3x04_site.
From L3 Require Import lin3x52_root.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Open Scope nat_scope.
Theorem empty_bottom2 k y e :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 12<=C -> C mod 4=2 ->
 Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) K1 1 (y+3*P+7) 3 e' /\
  forall T,den (lin3e729_slots.slotRuns P (lin3v15_empty.emptySlot k) T) 0inf=obj (den T 0inf).
Proof.
 intros C P K E L12 M Y Lim A.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (L:128<=P) by lia.
 destruct (lin3v15_empty.empty_slots_two k K E L12 M) as (Bo & Bf). fold P in Bo.
 destruct (empty_some k) as (n & G & f & b & Es).
 rewrite Es in Bo,Bf |- *. destruct b as [g|];cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bo,Bf;[|discriminate].
 destruct Bo as (_ & -> & W).
 destruct (lin3xs6_z_i24_link.pair_plain 19 P f g y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) L W Y Lim A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[exact Mg|]. intro T. exact (D T).
Qed.
Definition childRootS2 n gr : Prop :=
 let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 ~rootFirst k C /\
 forall U y e,
  Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) K1 1 (y+gr) 3 e' /\
   den (snd (seedAt k U)) 0inf=obj (den (secondOut k C U) 0inf).
Theorem child_root_empty2 n :
 let k:=level n in let C:=lin3e671_law.rootDate k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 12<=C -> C mod 4=2 -> childRootS2 n (3*upperP k+7).
Proof.
 intros k C K E L12 M. destruct (lin3v15_empty.empty_not_first k C K E) as (NF & NU).
 split;[exact NF|]. fold k C. intros U y e Y Lim A.
 destruct (empty_bottom2 k y e K E L12 M Y Lim A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[replace (y+(3*upperP k+7)) with (y+3*upperP k+7) by lia;exact Mg|].
 refine (eq_trans _ (D (secondOut k C U))). unfold seedAt. cbv zeta. fold C.
 destruct (first_dec k C) as [X|_];[contradiction|].
 destruct (full_dec k C) as [X|_];[contradiction|].
 unfold lin3v15_empty.emptySlot. cbv zeta. fold C.
 destruct (slots k C) as [[[? ?] ?] ?]. reflexivity.
Qed.
Local Opaque lin3e716_iter.rearAfter horizonX.
Local Transparent secondOut lin3e668_law.finalCall lin3e223_place.upperP.
