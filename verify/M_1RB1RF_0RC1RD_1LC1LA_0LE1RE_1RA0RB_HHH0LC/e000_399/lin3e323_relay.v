From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e39_link lin3e9_unit lin3e11_inv lin3e27_inv lin3e20_zone lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e227_upper lin3e223_cycle lin3e228_free lin3e223_place lin3e227_relay lin3e221_loop lin3e259_block lin3e257_measured lin3e36_resK lin3e323_land lin3e323_place lin3e323_base.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma keep_front d r xs j :
 0<j -> valid_writes d xs -> Firstd d r xs ->
 valid_writes d (firstn j xs) /\ Firstd d r (firstn j xs).
Proof.
 intros P A [X [Y Z0]]. split;[exact (TrGL_firstn _ _ _ _ _ _ xs j A)|].
 split;[exact X|]. split;[exact Y|]. destruct j;[lia|destruct xs;exact Z0].
Qed.
Lemma next_suffix d r xs Rt :
 exists R, denZ (dP d) (paid_zone d r xs) Rt=
 den (trailRuns (gapsOf (dP d) (fresh_prefix d r xs)) R) 0inf.
Proof. unfold denZ,paid_zone. cbn [runsZ]. rewrite split_trail. eexists. reflexivity. Qed.
Definition budget n N A Q :=
 let ka:=level n in
 2*pairsAt A (Q+1)<=N /\ fitsK ka (basePair ka (pairsAt A Q)+10) /\
 gates ka (indexAt A (Q+2)) (waitingAt A (Q+2)).
Definition front_cost ka v A Q j :=
 let d:=lowD ka v in let r:=currentR ka A Q in
 fits_before d r j (AP (dP d)) /\ (tollL (dP d)<=outR d r j)%Z.
Local Opaque balanceAt paid_zone valid_writes fresh_prefix outR fits_before.
Theorem root_turn n N l v A Q b c j :
 let ka:=level n in let d:=lowD ka v in let r:=currentR ka A Q in
 2<=A -> 0<j<=b -> budget n N A Q -> front_cost ka v A Q j ->
 RootInv n N l v A Q b c ->
 exists dst, c -[tm]->+ dst /\ RootInv n N l v A (Q+1) j dst.
Proof.
 intros ka d r B [P J] [U [F G]] [Fit Toll] (xs & Rt & Len & V & R & H).
 set (i:=indexAt A Q) in *. set (t:=waitingAt A Q) in *. set (k:=pairsAt A Q) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (C:pairsAt A (Q+1)=fourMore k) by (unfold k,pairsAt,fourMore;lia).
 assert (I1:indexAt A (Q+1)=nextEight i) by (unfold i,indexAt,pairsAt,nextEight;lia).
 assert (T1:waitingAt A (Q+1)=twoExtra t) by (unfold t,waitingAt,twoExtra;lia).
 replace (indexAt A (Q+2)) with (nextEight (nextEight i)) in G by (unfold i,indexAt,pairsAt,nextEight;lia).
 replace (waitingAt A (Q+2)) with (twoExtra (twoExtra t)) in G by (unfold t,waitingAt,twoExtra;lia).
 rewrite C in U.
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
 pose proof (proj1 (proj2 (proj2 (proj2 H)))) as Now.
 destruct (relay_step n N k i t _ l _ _ tail c U F (le_n _) G Step H)
   as (mid & dst & w & _ & Path & Run & End).
 exists dst. split;[exact (progress_trans _ _ _ _ Path Run)|].
 destruct (next_suffix d r ys tail) as [Rt' Eq].
 change (Relay n N (fourMore k) (nextEight i) (twoExtra t) l (denZ (dP d) (paid_zone d r ys) tail) dst) in End.
 rewrite Eq in End.
 exists (fresh_prefix d r ys),Rt'. unfold currentR. rewrite C,I1,T1. fold ka.
 refine (conj (eq_trans L Y) (conj W (conj _ End))).
 rewrite (next_value _ _ _ K Now). unfold scaleR,scG in Next. unfold r,currentR in Next. fold i t in Next. exact Next.
Qed.
