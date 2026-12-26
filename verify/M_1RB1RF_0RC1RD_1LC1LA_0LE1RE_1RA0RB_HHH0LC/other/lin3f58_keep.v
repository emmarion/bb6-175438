From L3 Require lin3e227_upper lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_tail lin3e566_law lin3e570_row lin3e653_start lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_prefix lin3e695_edge lin3e716_iter lin3e729_ready lin3f57_rear.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e227_upper lin3e659_bound lin3e663_drift lin3e664_prefix.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e39_inst lin3e663_rate.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e653_start lin3e565_tail lin3e570_row.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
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
From L3 Require Import lin3e39_inst lin3e227_upper.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e653_start lin3e664_prefix.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e570_row lin3e659_bound lin3e716_iter lin3e664_prefix lin3f57_rear lin3e566_law lin3e41_fin lin3e729_ready lin3e695_edge lin3e663_drift lin3e663_rate lin3e653_start.
Local Open Scope nat_scope.
Local Opaque wideMarker lin3e573_order.valueAt rowPrice tollL.
Lemma markers_from_last d r u t i :
 viable d r -> dlam d=lamT i -> 2<=retreat i -> forced d r u ->
 wideMarker d r u+2<=u/2 -> (0<t -> 0<wideMarker d r (u+t-1)) ->
 forall a,a<t -> 0<wideMarker d r (u+a) /\ wideMarker d r (u+a)+2<=savedCount d r u (u/2) a.
Proof.
 intros V L R F H0 Last a T.
 destruct V as (D & _ & B & _).
 assert (Pos:forall b,b<t -> 0<wideMarker d r (u+b)).
 { intros b Hb. destruct (drift d r u i b D B L F) as [Fb _].
   destruct (drift d r (u+b) i (t-1-b) D B L Fb) as [_ W].
   replace (u+b+(t-1-b)) with (u+t-1) in W by lia. specialize (Last ltac:(lia)). lia. }
 split;[exact (Pos a T)|].
 destruct a as [|a];cbn [savedCount].
 - rewrite Nat.add_0_r. exact H0.
 - destruct (drift d r u i a D B L F) as [Fa _].
   destruct (next_bar d r (u+a) i D B L Fa) as [_ W].
   pose proof (Pos (S a) T) as Q. replace (u+S a) with (S (u+a)) in * by lia. lia.
Qed.
Theorem third_keep k :
 let d:=d4K k 0 0 0 in let r:=thirdValue k 0 in
 let y:=horizonY k in let m:=thirdLength (horizonX k) in
 7<=k -> y<m -> (tollL (dP d)<=rowPrice d r y)%Z ->
 wideMarker d r y+2<=y/2 -> 0<wideMarker d r (m-1) ->
 shortKeep d r y (m-y).
Proof.
 intros d r y m K J Toll H0 Last.
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 destruct (ready_third k _ _ K X Y J) as (V & L & Rp & Du & _ & Mk).
 fold d r y in V,L,Rp,Du,Mk.
 pose proof (proj2 (first_iff d r y V Rp) Toll) as Fi.
 pose proof (forced_fit d r y Rp Fi) as Fo.
 split;[exists 2;exact L|]. split;[exact Du|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk|].
 refine (markers_from_last d r y (m-y) 2 V L _ Fo H0 _).
 - cbn. lia.
 - intros _. replace (y+(m-y)-1) with (m-1) by lia. exact Last.
Qed.
