From L3 Require lin3e20_zone lin3e227_upper lin3e38_lvl lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_stream lin3e570_block lin3e570_row lin3e653_start lin3e659_bound lin3e715_saved lin3e716_iter lin3e722_price lin3e725_tag lin3e729_caller lin3e729_ready lin3e735_plain lin3e736_bare lin3f57_third lin3f58_third lin3f62_scale lin3h97_row lin3h97_scan lin3i09_fee lin3i12_keep.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3e715_saved.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e715_saved.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e42_fast lin3e722_price.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e42_fast lin3e653_start lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_block lin3e725_tag lin3e722_price lin3e736_bare.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound lin3e716_iter lin3e715_saved.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter horizonX.
From L3 Require Import lin3e729_caller.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e729_caller lin3e716_iter lin3e725_tag lin3e566_law lin3e41_fin lin3e729_ready lin3f58_third lin3f62_scale lin3e735_plain lin3f57_third lin3e653_start lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e722_price lin3e570_block lin3e566_core lin3e566_stream.
Local Open Scope nat_scope.
Theorem none_bottom d r j :
 let P:=dP d in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z ->
 (forall i,1<=i<thirdDate j -> earlyPrice P (rowPrice d r i)) ->
 returnFields d r (thirdDate j)=(thirdDate j/2,rowGap d r j,None,None) /\ taggedGap (Pnx P) (rowGap d r j).
Proof.
 intros P R D Lm Pay. split;[exact (lin3i09_fee.fields_none d r j)|].
 rewrite <-(kept_gap d r j Lm).
 apply (lin3e736_bare.gap_reserve d r (localDate j) R D).
 intros i I. apply Pay. unfold localDate,thirdDate in *. lia.
Qed.
Lemma third_form k :
 let d:=d4K k 0 0 0 in let r:=thirdValue k 0 in
 let y:=horizonY k in let m:=thirdLength (horizonX k) in
 7<=k -> 2*(8*k+64)<=y -> y<m -> (tollL (PL k 3)<=rowPrice d r y)%Z ->
 wideMarker d r y+2<=y/2 -> 0<wideMarker d r (m-1) ->
 lin3h97_row.rowOK d r y /\ lin3h97_scan.guardsW d r y (y/2) (m-y) /\
 pricesFit d r m (savedCount d r y (y/2) (m-y)) /\
 savedCount d r y (y/2) (m-y)=wideMarker d r (m-1).
Proof.
 intros d r y m K U0 J Toll H0 Last.
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 refine (lin3i12_keep.row_form d r 2 y m (plain_third k K) (third_rapid k ltac:(lia))
   (lin3f62_scale.third_clear k y K U0) _ ltac:(lia) J (ready_third k _ _ K X Y) ltac:(cbn;lia) Toll
   (third_funded k (y-1) K ltac:(lia)) H0 Last).
 pose proof (proj1 (regPL k 3 ltac:(lia))) as F. change (976<=dP d) in F. lia.
Qed.
