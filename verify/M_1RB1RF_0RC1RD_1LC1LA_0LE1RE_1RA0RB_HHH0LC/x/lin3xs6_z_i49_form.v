(* lin3xs6_z_i49_form: lin3i49_form WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i49_form. *)
From L3 Require lin3e20_zone lin3e227_upper lin3e257_budget lin3e257_div lin3e257_measured lin3e271_full lin3e288_reserve lin3e35_kap lin3e38_lvl lin3e39_inst lin3e41_tow lin3e42_fast lin3e504_hist lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e584_plan lin3e584_row lin3e653_find lin3e659_bound lin3e663_rate lin3e669_origin lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e722_place lin3e722_price lin3e723_intro lin3e724_save lin3e724_tok lin3e725_tag lin3e729_caller lin3e729_ready lin3e729_row lin3e735_fee lin3e735_plain lin3e763_facts lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f59_rows lin3h101_row lin3h97_row lin3h97_scan lin3i09_fee lin3i12_fee lin3i12_keep lin3i12_rows lin3i38_kept lin3i41_prices lin3i42_link lin3xs6_z_i42_link lin3i43_lean lin3i43_slots.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e227_upper lin3e257_measured lin3e504_hist lin3e659_bound lin3e669_origin lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e39_inst lin3e663_rate.
From L3 Require Import lin3e653_find.
From L3 Require Import lin3e42_fast lin3e722_price lin3e723_intro lin3e724_save lin3e724_tok lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e42_fast lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_slots lin3e570_block lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e722_price.
From L3 Require Import lin3e257_budget.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e257_div.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e35_kap.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e653_find.
From L3 Require Import lin3e38_lvl lin3e725_tag.
From L3 Require Import lin3e257_budget lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e20_zone lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e584_row.
From L3 Require Import lin3e570_row lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e725_tag lin3e729_ready lin3e663_rate lin3f59_rows lin3e735_plain lin3f27_fold lin3e653_find lin3e565_tail.
From L3 Require Import lin3e729_ready lin3e763_facts lin3e570_slots lin3e570_block lin3e722_price.
From L3 Require Import lin3i49_form.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGap := lin3e566_stream.rowGap.
Lemma guard_form mg d r u m (v:lin3e257_budget.fields) (fr:lin3f27_link.front) lo hi :
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> u<m ->
 lin3h97_row.rowOK d r u -> lin3h97_scan.guardsW d r u (u/2) (m-u) ->
 pricesFit d r m (savedCount d r u (u/2) (m-u)) -> 0<savedCount d r u (u/2) (m-u) ->
 lin3i42_link.botOKG (dP d) (FE,3) v ->
 Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+3<=lin3e714_train.limit (dP d) ->
 lin3xs6_z_i42_link.rowGuardG mg d r u m v (fr,3) lo hi /\
 lin3i42_link.rowFrontG d r u m v (fr,3)=lin3i42_link.botG (FE,3) v.
Proof.
 intros R0 R1 J Ok Gd Pf Pos Bg Lo Hi. split.
 - unfold lin3xs6_z_i42_link.rowGuardG. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[exact (proj1 Ok)|]. split;[intros _;exact Ok|].
   split;[exact Gd|]. split;[exact Pf|].
   destruct (savedCount d r u (u/2) (m-u)) as [|c] eqn:Ec;[exfalso;lia|].
   split;[unfold lin3i42_link.gapsOKG;cbn [fst snd];destruct fr;auto|].
   split;[intros _;destruct fr;cbn;split;try reflexivity;discriminate|].
   split;[|exact (conj Lo Hi)].
   replace (m-u) with (S (m-1-u)) by lia. exact Bg.
 - unfold lin3i42_link.rowFrontG. replace (m-u) with (S (m-1-u)) by lia. reflexivity.
Qed.
Local Transparent returnFields.
Local Opaque returnFields.
