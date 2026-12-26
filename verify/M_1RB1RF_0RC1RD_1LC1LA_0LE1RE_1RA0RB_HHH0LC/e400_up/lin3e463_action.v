From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e11_inv lin3e20_zone lin3e30_carry.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e223_cycle lin3e223_place lin3e227_relay lin3e221_loop lin3e259_block lin3e257_measured lin3e323_place lin3e323_base lin3e323_relay lin3e368_origin lin3e369_relay lin3e374_dates lin3e445_loop lin3e221_place lin3e448_action lin3e460_one lin3e460_action lin3e463_keep lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Section LastRow.
Variable Saved:list run -> Prop.
Definition record_slot n irr l A Q c :=
 let ka:=level n in let w:=chosen ka irr A Q in
 exists R, Saved R /\
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 slot n irr (S (pairsB irr A Q)) (S (waitB irr A (Q+2))) (Placed w) l (den R 0inf) c.
Local Opaque balanceAt.
Theorem record_action n irr l v A Q c Rt pre post :
 let ka:=level n in let d:=lowD ka v in let r:=remB ka irr A Q in
 2<=A -> first_budget n irr A Q ->
 RelayAt n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l (denZ (dP d) pre Rt) c ->
 (forall X, AscV (dP d) X r pre (Z.to_N X) post) ->
 Saved (runsZ (dP d) post Rt) ->
 exists dst, c -[tm]->+ dst /\ record_slot n irr l A Q dst.
Proof.
 intros ka d r B [U [F G]] H Act P.
 set (i:=indexB irr A Q) in *. set (t:=waitB irr A Q) in *. set (k:=pairsB irr A Q) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (C:pairsB irr A (Q+1)=fourMore k) by (unfold k,pairsB,pairsAt,fourMore;lia).
 replace (indexB irr A (Q+2)) with (nextEight (nextEight i)) in G by (unfold i,indexB,indexAt,pairsAt,nextEight;lia).
 replace (waitB irr A (Q+2)) with (twoExtra (twoExtra t)) in G by (unfold t,waitB,waitingAt,twoExtra;lia).
 rewrite C in U.
 assert (Step:upperStep ka i t pre post).
 { intros a b0 _. specialize (Act (Z.of_N (bigToken a b0))). rewrite N2Z.id in Act. exact Act. }
 destruct (exact_relay n irr k i t _ l _ _ Rt c U F (le_n _) G Step H)
   as (mid & Path & V & End).
 exists mid. split;[exact Path|]. unfold record_slot. cbv zeta.
 replace (waitB irr A (Q+2)) with (twoExtra (twoExtra t)) by (unfold t,waitB,waitingAt,twoExtra;lia).
 exists (runsZ (dP d) post Rt). exact (conj P (conj V End)).
Qed.
Definition CloseBoth ka irr v A Q (b:nat->nat) (T:nat->list run->Prop) :=
 let d:=lowD ka v in let r:=remB ka irr A Q in
 forall ys tail, length ys=b (Q+1) -> valid_writes d ys -> Firstd d r ys ->
 T Q tail -> Saved (runsZ (dP d) (paid_zone d r ys) tail).
Theorem record_turn n irr l v A Q c (b:nat->nat) T :
 let j:=b (Q+1) in
 2<=A -> 0<j<=b Q -> first_budget n irr A Q -> root_price (level n) irr v A Q j ->
 CloseBoth (level n) irr v A Q b T -> Store n irr l v A Q b T c ->
 exists dst,c -[tm]->+ dst /\ record_slot n irr l A Q dst.
Proof.
 intros j B [P J] U0 [[Z|Fit] Toll] Close (xs & Rt & Len & V & F & Old & R);[lia|].
 set (ka:=level n) in *. set (d:=lowD ka v) in *. set (r:=remB ka irr A Q) in *.
 set (ys:=firstn j xs).
 assert (Y:length ys=j) by (unfold ys;rewrite firstn_length,Len,Nat.min_l;lia).
 destruct (keep_front d r xs j P V F) as [A0 B0]. fold ys in A0,B0.
 rewrite <-Y in Fit,Toll.
 destruct (bottom_place ka v ys r ltac:(unfold ka,level;lia) A0 B0 Fit Toll)
   as (W & L & Next & Act).
 set (suffix:=trailRuns (gapsOf (dP d) (skipn j xs)) Rt).
 assert (E:trailRuns (gapsOf (dP d) xs) Rt=trailRuns (gapsOf (dP d) ys) suffix).
 { unfold suffix,ys. rewrite <-split_trail. unfold gapsOf. rewrite <-map_app,firstn_skipn. reflexivity. }
 rewrite E in R.
 exact (record_action n irr l v A Q c suffix (bare (dP d) ys) (paid_zone d r ys)
   B U0 R Act (Close ys suffix Y A0 B0 Old)).
Qed.
End LastRow.
