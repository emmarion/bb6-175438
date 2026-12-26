From L3 Require lin3e227_upper lin3e318_three lin3e38_lvl lin3e41_tow lin3e437_six lin3e554_source lin3e565_tail lin3e566_law lin3e570_row lin3e584_plan lin3e584_row lin3e596_link lin3e641_begin lin3e648_initial lin3e653_site lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e716_iter lin3e725_tag lin3e726_cap lin3e729_ready lin3e729_row lin3e786_ready lin3f59_rows lin3h95_scale lin3h97_row lin3h97_scan lin3i12_four lin3i12_keep lin3i12_scale.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e318_three.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e596_link lin3e653_start lin3e565_tail lin3e570_row lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e584_row.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e716_iter lin3e318_three lin3e725_tag lin3e566_law lin3e729_ready lin3f59_rows lin3e653_site lin3e653_start lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt fourthAge.
From L3 Require Import lin3e729_ready lin3e566_law lin3e596_link lin3e641_begin lin3e648_initial.
Local Open Scope nat_scope.
Lemma second_form k :
 let d:=secondD k in let r:=initialUpper k in
 let x:=horizonX k in let m:=S (lin3e668_law.finalCall (lin3e671_law.rootDate k)) in
 7<=k -> 2*(8*k+64)<=x -> x<=lin3e668_law.finalCall (lin3e671_law.rootDate k) ->
 (tollL (dP d)<=rowPrice d r x)%Z ->
 wideMarker d r x+2<=x/2 -> 0<wideMarker d r (m-1) ->
 lin3h97_row.rowOK d r x /\ lin3h97_scan.guardsW d r x (x/2) (m-x) /\
 pricesFit d r m (savedCount d r x (x/2) (m-x)) /\
 savedCount d r x (x/2) (m-x)=wideMarker d r (m-1).
Proof.
 intros d r x m K U0 J Toll H0 Last.
 pose proof (computed_second k K) as X. fold x in X.
 pose proof (plain_second k K) as Pl. fold d r in Pl.
 destruct (lin3e726_cap.second_ready k K) as [V Rp]. fold d r in V,Rp.
 pose proof (proj1 (lin3h95_scale.second_lean d r k x K eq_refl (scale3_here k) (offset3_here k) Pl Rp U0)) as Cl.
 refine (lin3i12_keep.row_form d r 1 x m Pl Rp Cl _ ltac:(lia) ltac:(unfold m;lia)
   (proj2 (lin3e786_ready.second_ready k x _ K X J)) ltac:(cbn;lia) Toll
   (regular_paid3 k x (x-1) ltac:(lia) X ltac:(lia)) H0 Last).
 pose proof (proj1 (regPL k 2 ltac:(lia))) as F. change (976<=dP d) in F. lia.
Qed.
Local Transparent fourthAge.
Lemma fourth_form k a :
 let d:=lin3e584_row.profile k 0 in let r:=lin3e584_plan.amount k 0 in
 let m:=thirdLength (horizonY k) in let u:=fourthAge k in
 k=a+7 -> 2*(8*k+80)<=u -> u<m -> (tollL (PL k 4)<=rowPrice d r u)%Z ->
 wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) ->
 lin3h97_row.rowOK d r u /\ lin3h97_scan.guardsW d r u (u/2) (m-u) /\
 pricesFit d r m (savedCount d r u (u/2) (m-u)) /\
 savedCount d r u (u/2) (m-u)=wideMarker d r (m-1).
Proof.
 intros d r m u Ek U0 J Toll H0 Last. assert (K:7<=k) by lia.
 pose proof (lin3f59_rows.profile_basic k 0 m K ltac:(lia)) as (_ & _ & Pl & _ & _ & Fund).
 change (plainRow d r) in Pl. change (forall i,i<u -> rowFund d r i) in Fund.
 destruct (fourth_credit k a Ek) as (P & Lm & C & _). fold d in P,Lm,C.
 pose proof (ready_higher k 0 r (S a) _ m K ltac:(lia) (fourth_facts k a Ek) (fun _=>eq_refl)) as Rd.
 cbv zeta in Rd. change (lin3e729_row.readyRow d r 3 u m) in Rd.
 pose proof (lin3i12_four.fourth_rapid k a Ek) as Rp. change (rapid d) in Rp.
 pose proof (proj1 (lin3i12_scale.fourth_lean_any d r k _ K P Lm C Pl Rp U0)) as Cl.
 assert (U1:u-1<u) by (clear - U0;lia). assert (U3:3<=u) by (clear - U0;lia).
 refine (lin3i12_keep.row_form d r 3 u m Pl Rp Cl _ U3 J Rd ltac:(cbn;lia) ltac:(rewrite P;exact Toll)
   (Fund _ U1) H0 Last).
 rewrite P. pose proof (proj1 (regPL k 4 ltac:(lia))). lia.
Qed.
