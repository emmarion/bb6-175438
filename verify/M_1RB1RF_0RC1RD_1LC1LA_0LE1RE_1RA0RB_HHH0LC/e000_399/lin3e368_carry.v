From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e212_merge lin3e212_short lin3e36_resK lin3e115_entry lin3e35_size lin3e220_merge lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_blocks lin3e221_cross lin3e221_place lin3e221_full lin3e222_values lin3e222_pair.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem carry_at ka nn b t w g L r c :
 let i:=i6K ka b in let j:=2+t in
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 mergeOK ka i t -> childOK ka i j w -> (ccUK ka<=Z.of_nat g)%Z ->
 pairState ka b t (Placed w) (two_more ka b L) (olderGap ka g r) c ->
 (0<signedM ka i j w)%Z /\
 exists s m, childNumbers ka i j w s m /\
 c -[tm]->+ ascent ka L (blocks ka i t) s m g r.
Proof.
 intros i j K F Y (E & V & B) A G (X & W & ->).
 change (4100<=w) in W.
 set (R:=olderGap ka g r).
 pose proof (hl_K ka K) as H.
 destruct (cross_all ka nn b t L (trainS (PK ka) (N.of_nat w) R)
   (6*LpN (PK ka)) K F Y X E ltac:(clear - H;lia)) as (Z0 & S1 & U & D & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P
   by (rewrite LpN_eq;lia).
 fold i j in Z0,S1,U,D,P.
 destruct (regular_merge ka i j L (blocks ka i t) w R _ _ K ltac:(unfold j;lia)
   V B W Z0 S1 U D) as (rho & m & M & T).
 destruct (frozen_carry ka i j w rho m g L (blocks ka i t) r K W M A G) as (O & s & x & C & Q).
 split;[exact O|]. exists s,x. split;[exact C|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ T Q)).
Qed.
