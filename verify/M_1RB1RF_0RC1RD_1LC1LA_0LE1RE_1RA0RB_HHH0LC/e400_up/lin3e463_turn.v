From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e11_inv lin3e20_zone lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e228_free lin3e257_gate lin3e257_measured lin3e259_block lin3e323_base lin3e323_land lin3e323_place lin3e323_relay lin3e336_piece lin3e336_rows lin3e369_relay lin3e374_dates lin3e39_link lin3e41_tow lin3e445_loop lin3e445_root lin3e462_span lin3e463_keep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e39_link lin3e11_inv lin3e20_zone lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e223_cycle lin3e228_free lin3e223_place lin3e227_relay lin3e221_loop lin3e259_block lin3e257_measured lin3e323_land lin3e323_place lin3e323_base lin3e323_relay lin3e369_relay lin3e374_dates lin3e445_root lin3e445_loop lin3e336_piece lin3e336_rows lin3e463_keep lin3e462_span.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque balanceAt paid_zone lin3e316_cross.valid_writes fresh_prefix outR lin3e316_cross.fits_before.
Theorem advance_store n irr l v A Q (counts:nat->nat) T c :
 let b:=counts Q in let j:=counts (Q+1) in
 let ka:=level n in let d:=lowD ka v in let r:=remB ka irr A Q in
 2<=A -> 0<j<=b -> root_budget n irr A Q -> root_price ka irr v A Q j ->
 PropBoth ka irr v A Q counts T -> Store n irr l v A Q counts T c ->
 exists dst, c -[tm]->+ dst /\ Store n irr l v A (Q+1) counts T dst.
Proof.
 intros b j ka d r B [P J] [U [F G]] [[Z|Fit] Toll] NextT (xs & Rt & Len & V & R & Old & H);[lia|].
 fold b in Len.
 set (i:=indexB irr A Q) in *. set (t:=waitB irr A Q) in *. set (k:=pairsB irr A Q) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (C:pairsB irr A (Q+1)=fourMore k) by (unfold k,pairsB,pairsAt,fourMore;lia).
 assert (I1:indexB irr A (Q+1)=nextEight i) by (unfold i,indexB,indexAt,pairsAt,nextEight;lia).
 assert (T1:waitB irr A (Q+1)=twoExtra t) by (unfold t,waitB,waitingAt,twoExtra;lia).
 replace (indexB irr A (Q+2)) with (nextEight (nextEight i)) in G by (unfold i,indexB,indexAt,pairsAt,nextEight;lia).
 replace (waitB irr A (Q+2)) with (twoExtra (twoExtra t)) in G by (unfold t,waitB,waitingAt,twoExtra;lia).
 rewrite C in U.
 set (ys:=firstn j xs).
 assert (Y:length ys=j) by (unfold ys;rewrite firstn_length,Len,Nat.min_l;lia).
 destruct (keep_front d r xs j P V R) as [A0 B0]. fold ys in A0,B0.
 rewrite <-Y in Fit,Toll.
 destruct (bottom_place ka v ys r K A0 B0 Fit Toll) as (W & L & Next & Act).
 set (tail:=trailRuns (gapsOf (dP d) (skipn j xs)) Rt).
 assert (E:trailRuns (gapsOf (dP d) xs) Rt=trailRuns (gapsOf (dP d) ys) tail).
 { unfold tail,ys. rewrite <-split_trail. unfold gapsOf. rewrite <-map_app,firstn_skipn. reflexivity. }
 change (RelayAt n irr k i t l (den (trailRuns (gapsOf (dP d) xs) Rt) 0inf) c) in H. rewrite E in H.
 assert (Step:upperStep ka i t (bare (dP d) ys) (paid_zone d r ys)).
 { intros a b0 _. specialize (Act (Z.of_N (bigToken a b0))). rewrite N2Z.id in Act. exact Act. }
 pose proof (proj1 (proj2 (proj2 (proj2 H)))) as Now.
 destruct (relay_both n irr k i t _ l _ _ tail c U F (le_n _) G Step H)
   as (mid & dst & w & _ & Path & Run & End).
 exists dst. split;[exact (progress_trans _ _ _ _ Path Run)|].
 set (Rt':=placed_run (dP d) (row_pay d r ys) tail).
 change (RelayAt n irr (fourMore k) (nextEight i) (twoExtra t) l (denZ (dP d) (paid_zone d r ys) tail) dst) in End.
 unfold denZ in End. rewrite detach in End.
 exists (fresh_prefix d r ys),Rt'. unfold remB. rewrite C,I1,T1. fold ka.
 refine (conj (eq_trans L Y) (conj W (conj _ (conj (NextT ys tail Y A0 B0 Old) End)))).
 rewrite (next_value _ _ _ K Now). unfold scaleR,scG in Next. unfold r,remB in Next. fold i t in Next. exact Next.
Qed.
