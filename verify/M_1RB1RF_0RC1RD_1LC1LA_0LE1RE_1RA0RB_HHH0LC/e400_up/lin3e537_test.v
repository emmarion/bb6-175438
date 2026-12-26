From L3 Require lin3e15_ucls lin3e20_zone lin3e39_ncfz lin3e40_w4 lin3e41_fin lin3e503_direct lin3e514_deficit lin3e537_cross lin3e537_digit lin3e537_single.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
From L3 Require Import lin3e503_direct lin3e514_deficit.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
From L3 Require Import lin3e40_w4 lin3e537_cross.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e537_single lin3e537_digit lin3e39_ncfz lin3e41_fin lin3e15_ucls.
Local Open Scope nat_scope.
Definition fourthTests ka x :=
 let C:=Pnx (upstairs ka) in
 single_land C (Z.to_N x) /\ merge_test C (D04K ka) x.
Theorem fourth_iff ka x :
 60<=ka -> (lo4K ka<=x<=M4K ka)%Z ->
 (loneAdmission (d4K ka 0 0 0) x <-> fourthTests ka x).
Proof.
 intros K B. set (C:=Pnx (upstairs ka)).
 assert (U:4<=C) by (unfold C,Pnx;lia).
 pose proof (single_iff C (Z.to_N x) ltac:(lia)) as E.
 split.
 - intros [[_ [_ [_ T]]] M].
   change (Forall (fun r=>(lo4K ka<=r<=M4K ka)%Z /\ LandG ucb3 C (Z.to_N r)) [x]) in T.
   inversion T as [|? ? [_ A] _]. exact (conj (proj1 E A) M).
 - intros [A M]. split;[|exact M].
   split;[exact (lvg4_K ka ltac:(lia))|]. split;[exact U|].
   split;[constructor|].
   change (Forall (fun r=>(lo4K ka<=r<=M4K ka)%Z /\ LandG ucb3 C (Z.to_N r)) [x]).
   constructor;[exact (conj B (proj2 E A))|constructor].
Qed.
