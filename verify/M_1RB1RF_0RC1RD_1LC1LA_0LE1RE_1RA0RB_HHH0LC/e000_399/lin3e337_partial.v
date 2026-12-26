From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e11_inv lin3e20_zone lin3e220_choice lin3e221_blocks lin3e221_full lin3e221_loop lin3e221_place lin3e223_cycle lin3e223_place lin3e227_relay lin3e257_measured lin3e259_block lin3e316_cross lin3e323_base lin3e323_place lin3e323_relay lin3e325_branch lin3e334_record lin3e334_value lin3e337_keep lin3e36_resK lin3e41_tow lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e11_inv lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e223_place lin3e227_relay lin3e259_block lin3e257_measured lin3e323_place lin3e323_base lin3e323_relay lin3e221_full lin3e221_place lin3e220_choice lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e36_resK lin3e325_branch lin3e334_value lin3e334_record lin3e337_keep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition CloseAt ka v A q (counts:nat->nat) (T:nat->list run->Prop) (U:list run->Prop) :=
 let d:=lowD ka v in let r:=currentR ka A q in
 forall ys tail, length ys=counts (q+1) -> valid_writes d ys -> Firstd d r ys ->
 T q tail -> U (runsZ (upperP ka) (paid_zone d r ys) tail).
Definition Saved n N l A Q (U:list run->Prop) dst :=
 let ka:=level n in let h:=indexAt A (Q+2) in let f:=waitingAt A (Q+2) in
 let k:=pairsAt A Q in
 ~enables ka (h+4) (S f) /\
 exists R, U R /\ PairInv n N (S (S k)) (S f) (Returned (countM ka (h+2) (S (2+f)))) l
    (frozenM ka (h+2) (S f) (emitted ka A Q) (den R 0inf)) dst.
Local Opaque balanceAt paid_zone valid_writes lin3e323_land.fresh_prefix lin3e257_gate.outR fits_before.
Theorem save_partial n N l v A Q (counts:nat->nat) T U c :
 let b:=counts Q in let j:=counts (Q+1) in
 let ka:=level n in let d:=lowD ka v in let r:=currentR ka A Q in
 2<=A -> 0<j<=b ->
 2*pairsAt A (Q+1)<=N -> fitsK ka (basePair ka (pairsAt A Q)+10) ->
 split_test ka (indexAt A (Q+2)) (waitingAt A (Q+2)) ->
 front_cost ka v A Q j -> CloseAt ka v A Q counts T U -> Keep n N l v A Q counts T c ->
 exists dst, c -[tm]->+ dst /\ Saved n N l A Q U dst.
Proof.
 intros b j ka d r B [P J] Enough F [A1 [A2 A3]] [Fit Toll] Save (xs & Rt & Len & V & R & Old & H).
 fold b in Len.
 set (i:=indexAt A Q) in *. set (t:=waitingAt A Q) in *. set (k:=pairsAt A Q) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (C:pairsAt A (Q+1)=fourMore k) by (unfold k,pairsAt,fourMore;lia).
 assert (I2:indexAt A (Q+2)=nextEight (nextEight i)) by (unfold i,indexAt,pairsAt,nextEight;lia).
 assert (T2:waitingAt A (Q+2)=twoExtra (twoExtra t)) by (unfold t,waitingAt,twoExtra;lia).
 rewrite I2,T2 in A1,A2. rewrite C in Enough.
 set (ys:=firstn j xs).
 assert (Y:length ys=j) by (unfold ys;rewrite firstn_length,Len,Nat.min_l;lia).
 destruct (keep_front d r xs j P V R) as [A0 B0]. fold ys in A0,B0.
 rewrite <-Y in Fit,Toll.
 destruct (bottom_place ka v ys r K A0 B0 Fit Toll) as (W & L & Next & Act).
 set (tail:=trailRuns (gapsOf (dP d) (skipn j xs)) Rt).
 assert (E:trailRuns (gapsOf (dP d) xs) Rt=trailRuns (gapsOf (dP d) ys) tail).
 { unfold tail,ys. rewrite <-split_trail. unfold gapsOf. rewrite <-map_app,firstn_skipn. reflexivity. }
 change (Relay n N k i t l (den (trailRuns (gapsOf (dP d) xs) Rt) 0inf) c) in H. rewrite E in H.
 assert (Step:upperStep ka i t (bare (dP d) ys) (paid_zone d r ys)).
 { intros a b0 _. specialize (Act (Z.of_N (bigToken a b0))). rewrite N2Z.id in Act. exact Act. }
 destruct (relay_value n N k i t _ l _ _ tail c Enough F (le_n _) A1 A2 Step H)
   as (dst & Run & End).
 exists dst. split;[exact Run|]. split;[exact A3|].
 exists (runsZ (upperP ka) (paid_zone d r ys) tail). split.
 - exact (Save ys tail Y A0 B0 Old).
 - unfold emitted. fold i t. rewrite I2,T2. exact End.
Qed.
