From L3 Require lin3e11_inv lin3e20_zone lin3e257_gate lin3e258_scale lin3e30_carry lin3e316_place lin3e316_wide lin3e323_base lin3e323_land lin3e323_place lin3e323_relay lin3e336_piece lin3e336_rows lin3e38_sz lin3e41_tow lin3e443_wide lin3e462_piece lin3e465_bounds lin3e465_paid lin3e465_read.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e11_inv lin3e20_zone lin3e30_carry lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_place lin3e258_scale lin3e323_land lin3e323_place lin3e323_base lin3e323_relay lin3e443_wide lin3e465_read lin3e465_paid lin3e465_bounds lin3e462_piece lin3e336_rows lin3e336_piece lin3e38_sz.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition two_rows P j b R base :=
 exists tail,band_read P j R tail /\ band_read P (b-j) tail base.
Local Opaque lin3e316_cross.valid_writes fresh_prefix scaleR lin3e316_cross.fits_before outR pay_band.
Theorem pay_twice d r b Rt base j :
 let P:=dP d in let u:=scaleR d r in
 1<=P -> RegSz P -> residues d ->
 LvD d -> fixedClass d -> wide d -> paid_front d r b Rt base ->
 0<j<=b -> place_guard d u j -> pay_band d r b -> pay_band d u j ->
 exists pre post tail,
 Rt=runsZ P pre tail /\
 (forall X, AscV P X u pre (Z.to_N X) post) /\
 two_rows P j b (runsZ P post tail) base.
Proof.
 intros P u Pos Sz Res D C W Old [P0 J] [[Z|Fit] Toll] Lo Hi;[lia|].
 destruct (read_paid d r b Rt base j Pos Sz Res Lo Old) as (xs & g & Len & V & F & -> & Prev).
 set (R:=placed_run P g base).
 set (ys:=firstn j xs).
 assert (Y:length ys=j) by (unfold ys;rewrite firstn_length,Len,Nat.min_l;lia).
 destruct (keep_front d u xs j P0 V F) as [A B]. fold ys in A,B.
 rewrite <-Y in Fit,Toll.
 destruct (write_wide d ys u D C W A B Fit Toll) as (U & L & N & Act).
 pose proof (exit_mod d u ys D W A B Fit) as Mod.
 set (tail:=trailRuns (gapsOf P (skipn j xs)) R).
 exists (bare P ys),(paid_zone d u ys),tail.
 split.
 - unfold bare,tail,ys,R. cbn [runsZ runsA runsB]. rewrite <-split_trail.
   unfold gapsOf. rewrite <-map_app,firstn_skipn. reflexivity.
 - split;[exact Act|].
   assert (New:paid_front d u j (runsZ P (paid_zone d u ys) tail) tail).
   { exists (fresh_prefix d u ys). rewrite <-Y.
     split;[exact L|]. split;[exact U|]. split;[exact N|]. split;[exact Mod|].
     unfold paid_zone. cbn [runsZ]. rewrite split_trail. reflexivity. }
   destruct (read_paid d u j _ tail 0 Pos Sz Res Hi New) as (zs & h & _ & _ & _ & Eq & Last).
   exists tail. split;[|exact Prev]. rewrite Eq. rewrite Nat.sub_0_r in Last. exact Last.
Qed.
