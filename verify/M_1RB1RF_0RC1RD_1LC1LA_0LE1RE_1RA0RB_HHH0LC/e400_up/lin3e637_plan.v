From L3 Require lin3e41_tow lin3e42_fast lin3e521_scale lin3e552_scan lin3e558_chain lin3e558_quiet lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e572_short lin3e582_flow lin3e583_four lin3e637_credit.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e582_flow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e521_scale.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e552_scan lin3e570_row lin3e570_lift lin3e570_slots.
Local Open Scope nat_scope.
Local Opaque lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e540_touch.atDate lin3e525_bridge.freeAt rowIn emptySlots.
From L3 Require Import lin3e583_four lin3e572_short lin3e570_quiet lin3e558_quiet.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e583_four lin3e41_tow lin3e42_fast lin3e521_scale lin3e552_scan lin3e558_chain lin3e558_quiet lin3e570_quiet lin3e570_row lin3e570_slots lin3e572_short lin3e582_flow lin3e637_credit.
Local Open Scope nat_scope.
Local Transparent emptySlots.
Lemma early_short d r p y t :
 let P:=dP d in
 5<=P -> RegA P -> spacing P p -> initialBill d r ->
 earlyCredit P y -> emptySlots d r 1 (N.of_nat y) t [] ->
 exists z w,rowActions P (rowIn d r) 1 3 true (dbHeight P p) t true (dbHeight P p) z /\
   present d r 4 z /\ routeAt P (rowIn d r 4) true (dbHeight P p) z false (dvHeight P p) w /\
   observed P (rowIn d r 4) z w /\ w<>[] /\ List.tl w=[].
Proof.
 intros P U R S0 (F & L & B) Y (A & Vis & Last).
 destruct (row_three d r 1 (N.of_nat y) t true (dbHeight P p)
    (fun u V=>F u ltac:(lia)) A Vis) as (s & W & J & T & D).
 rewrite (row_slots d r 1 _ eq_refl) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite T,Last in Z0.
 assert (C:(4100<=feeAt d r 1)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r 4 (F 4 ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (price_cap d r 1 (F 1 ltac:(lia))) as K.
 pose proof (short_credit P y (rowPrice d r 1) (rowPrice d r 2) R Y
    K (price_cap d r 2 (F 2 ltac:(lia)))) as X.
 destruct (route_choice d (rowIn d r 4) (rowList d r 4) (rowPrice d r 4)
    (feeAt d r 1) (savedAt d r 1 (N.of_nat y)) p U Q (proj1 (price_position d r 4 M))
    C L B X S0) as (w & V & H).
 exists s,w. split;[exact W|]. split;[exact J|]. rewrite Z0. exact (conj V H).
Qed.
