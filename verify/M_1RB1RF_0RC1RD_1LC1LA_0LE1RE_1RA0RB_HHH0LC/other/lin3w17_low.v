From L3 Require lin3e227_upper lin3e41_tow lin3e437_six lin3e554_source lin3e570_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_edge lin3e725_tag lin3e726_cap lin3e786_ready lin3e786_switch lin3f57_rear lin3f58_keep lin3h95_scale lin3x04_dec.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e227_upper lin3e659_bound lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e570_row lin3e725_tag.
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
From L3 Require Import lin3e227_upper lin3e671_law lin3e786_switch.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e659_bound.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e786_switch lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3f57_rear.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e725_tag lin3e695_edge lin3f58_keep lin3f57_rear lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e725_tag.
Local Open Scope nat_scope.
Theorem keep_after k m : 7<=k -> let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 x mod 2=0 -> x<m -> (tollL (dP d)<=rowPrice d r (S x))%Z -> wideMarker d r (S x)+2<=S x/2 -> 0<wideMarker d r m ->
 lin3f57_rear.shortKeep d r (S x) (m-x).
Proof.
 intros K d r x Ev J Toll H0 Last.
 assert (Half:S x/2=x/2).
 { pose proof (Nat.div_mod x 2 ltac:(lia)). pose proof (Nat.div_mod (S x) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). lia. }
 destruct (proj2 (lin3e786_ready.second_ready k x m K (lin3e653_start.computed_second k K) ltac:(lia)) ltac:(lia)) as (V & Li & Rp & Du & Line & Mk).
 fold d r in V,Li,Rp,Du,Line,Mk.
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi.
 pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 split;[exists 1;exact Li|].
 split;[intros v i Hv Hi;exact (Du v i ltac:(lia) ltac:(rewrite Half in Hi;exact Hi))|].
 split;[exact Fi|]. split;[exact Fo|].
 split;[intros v i Hv Hi;exact (Mk v i ltac:(lia) ltac:(rewrite Half in Hi;exact Hi))|].
 refine (lin3f58_keep.markers_from_last d r (S x) (m-x) 1 V Li ltac:(cbn;lia) Fo H0 _).
 intros _. replace (S x+(m-x)-1) with m by lia. exact Last.
Qed.
Theorem low_dec k : 7<=k -> let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalCall (lin3e671_law.rootDate k) in
 x mod 4=2 -> secondToll k=false -> x+4<=m -> 2*(8*k+64)<=x -> wideMarker d r x=x/2 ->
 (tollL (dP d)<=rowPrice d r (S x))%Z -> wideMarker d r (S x)+2<=S x/2 -> 0<wideMarker d r m -> lin3x04_dec.lowDec k.
Proof.
 intros K d r x m M4 T0 J Big Wx Toll H0 Last.
 assert (Ev:x mod 2=0).
 { pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod x 2 ltac:(lia)). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). lia. }
 unfold lin3x04_dec.lowDec. cbv zeta. fold d r x m.
 split;[exact M4|]. split;[exact T0|]. split;[clear -J;lia|]. split;[exact Wx|]. split.
 - exact (proj1 (lin3h95_scale.second_lean d r k (S x) K eq_refl eq_refl eq_refl (lin3e725_tag.plain_second k K)
     (proj2 (lin3e726_cap.second_ready k K)) ltac:(clear -Big;lia))).
 - exact (keep_after k m K Ev ltac:(clear -J;lia) Toll H0 Last).
Qed.
