From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e608_fold lin3e702_case lin3e707_token lin3e708_row lin3e709_finish lin3e709_stock lin3e710_rear lin3e712_rest lin3e712_view lin3e713_cash lin3e713_outer lin3e713_room lin3e714_train lin3e714_unit lin3e93_sweep lin3e96_ind lin3e9_inv lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e671_law.rootDate.
From L3 Require Import lin3e223_place lin3e702_case lin3e96_ind lin3e35_kap lin3e608_fold lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e708_row lin3e709_finish lin3e709_stock lin3e9_inv lin3e710_rear lin3e20_zone lin3e105_skel lin3e707_token lin3e712_rest lin3e712_view lin3e713_room lin3e713_cash lin3e713_outer lin3e714_train lin3e714_unit lin3e93_sweep.
Local Open Scope nat_scope.
Definition afterHigh n q T dst :=
 let k:=level n in
 exists d W G t,outputPhase 9 (upperP k) (Nat.even (stock n q)) (sweepSize n q)
   (rN (paidGap k q)) d /\ Rep d W G /\
 dst=counted (S n) d W G t (fun r=>trailR (previousGaps k q) (den T r)).
Theorem high_read n q s :
 let k:=level n in 7<=k -> lowerBand k q -> exactHead k q ->
 atGap k (Nat.even (stock n q)) (sweepSize n q) s ->
 exists d,vobj s (highObject k q)=Some d /\
 outputPhase 9 (upperP k) (Nat.even (stock n q)) (sweepSize n q) (rN (paidGap k q)) d.
Proof.
 intros k K H X A. destruct (high_space n q K H) as (L & U). fold k in L,U.
 destruct (large_scale k ltac:(lia)) as (Z & Y & B).
 assert (P:128<=upperP k) by (unfold upperP,Pnx,PK;lia).
 eapply full_unit;[lia|exact P|lia|exact U| | |exact (end_price k q K H)].
 - apply (lift_input (p4 (PK k)) (upperP k) (Nat.even (stock n q)) (sweepSize n q) s ltac:(lia) P L). destruct (Nat.even (stock n q));exact A.
 - split;[|exact (external_cap k q K H X)].
   pose proof (proj1 (proj1 (proj2 X))). pose proof (big_price _ P). lia.
Qed.
Theorem high_step n q T c :
 let k:=level n in 7<=k -> lowerBand k q -> exactHead k q ->
 beforeHigh n q T c -> exists dst,c -[tm]->* dst /\ afterHigh n q T dst.
Proof.
 intros k K H X (s & W & G & t & A & V & ->).
 destruct (high_read n q s K H X A) as (d & E & B).
 destruct (full_motion _ _ _ _ E _ _ V (Lpin (S n)) t
    (trailR (previousGaps k q) (den T 0inf))) as (W1 & G1 & t1 & F & Run & Eq).
 eexists. split;[exact Run|]. exists d,W1,G1,t1. exact (conj B (conj F eq_refl)).
Qed.
