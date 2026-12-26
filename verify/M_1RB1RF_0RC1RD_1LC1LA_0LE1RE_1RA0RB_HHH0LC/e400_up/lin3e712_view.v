From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e111_item lin3e123_chk lin3e17_val lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e331_unit lin3e34_tr lin3e504_hist lin3e51_sweepv lin3e525_tick lin3e573_order lin3e608_fold lin3e661_place lin3e702_case lin3e708_row lin3e709_finish lin3e709_stock lin3e710_exact lin3e710_pass lin3e712_place lin3e712_rest lin3e93_sweep lin3e9_inv.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e573_order lin3e221_loop lin3e257_measured lin3e504_hist lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e227_upper lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker capital lin3e570_row.rowPrice valueAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e671_law.rootDate.
From L3 Require Import lin3e223_place lin3e702_case lin3e608_fold lin3e331_unit lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e708_row lin3e709_finish lin3e709_stock lin3e9_inv lin3e710_exact lin3e20_zone lin3e710_pass lin3e712_place lin3e712_rest lin3e661_place lin3e525_tick lin3e51_sweepv lin3e111_item lin3e123_chk lin3e17_val lin3e34_tr lin3e93_sweep.
Local Open Scope nat_scope.
Definition paidGap k q :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 Z.to_N (valueAt d r (S q) 0-tollL (upperP k)).
Definition highObject k q :=
 OA (externalGap k q :: dtsN (S (upperP k))) (paidGap k q).
Lemma unpack_front k q T :
 trailR [externalGap k q] (den (lastObject k q T) 0inf)=
 objsV [highObject k q] (den T 0inf).
Proof.
 set (P:=upperP k).
 pose proof (packed_unit [externalGap k q;sixGap P] P (paidGap k q) T
   ltac:(unfold P,upperP,Pnx;lia)) as H.
 unfold packA in H. cbn [toS itemsV] in H.
 rewrite combined,explicit_gaps,unit_expand in H by (unfold P,upperP,Pnx;lia).
 unfold lastObject,finalUnit,installed. cbn [lvOf runsZ].
 rewrite trailRuns_den. rewrite <-trailR_app. exact H.
Qed.
Definition beforeHigh n q T dst :=
 let k:=level n in
 exists s W G t,atGap k (Nat.even (stock n q)) (sweepSize n q) s /\ Rep s W G /\
 dst=counted (S n) s W G t
   (fun r=>objsV [highObject k q] (trailR (previousGaps k q) (den T r))).
Theorem read_to_high n q T dst :
 let k:=level n in 7<=k -> lowerBand k q ->
 atHead n q (lastObject k q (trailRuns (previousGaps k q) T)) dst ->
 beforeHigh n q T dst.
Proof.
 intros k K H (s & W & G & t & B & A & D).
 exists s,W,G,t. split;[exact B|]. split;[exact A|].
 unfold counted,exposed in *. fold k in D. rewrite (proj1 (no_prefix k q K H)),unpack_front,trailRuns_den in D.
 exact D.
Qed.
