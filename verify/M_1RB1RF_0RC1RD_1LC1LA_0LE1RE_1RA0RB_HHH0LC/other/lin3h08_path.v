From BusyCoq Require TM.
From L3 Require lin3d31_orbit.
From L3 Require Import lin3e582_path lin3e223_eight lin3e230_enter lin3e500_amount lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e20_zone lin3e41_tow lin3e223_place lin3e224_rear lin3e222_child lin3e227_relay lin3e277_rows lin3e221_loop lin3h07_young.
Import ListNotations.
Local Open Scope nat_scope.
Lemma open_upT n Fb R Q z c :
 let ka:=level n in let i:=17+8*Q in let t:=2+2*Q in
 freeAtT n Fb R Q z c ->
 exists u x Y, carryData ka (i+8) (S (S t)) u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeftT n Fb Q) u x Y (denZ (upperP ka) z R).
Proof.
 intros ka i t. unfold freeAtT,freeLeftT. fold ka i t.
 destruct (Q <? first_dateT ka).
 - intros (_ & u & x & C & V & ->).
   exists u,x,(N.of_nat (afterChild ka (lin3e500_amount.saved_gap ka i t))).
   pose proof (proj1 C) as T. rewrite upperSize in T,V.
   refine (conj C (conj T (conj _ _))).
   + fold ka i t in V. lia.
   + unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
 - intros (_ & _ & _ & G & A & s & m & u & x & B & C & ->).
   assert (K:3<=ka) by (unfold ka,level;lia).
   pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
   pose proof (proj1 C) as T. rewrite upperSize in D,T.
   exists u,x,(N.of_nat (afterChild ka (newGap ka (nextEight i) (twoExtra t) s m))).
   refine (conj C (conj T (conj _ _))).
   + fold ka i t in D. lia.
   + unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
Qed.
Definition atShortT n Fb R Q ds ss dst :=
 let ka:=level n in let i:=17+8*Q in let t:=2+2*Q in
 exists u x, carryData ka (i+8) (S (S t)) u x /\
 stopped_rows ds ss (balanceAt ka i t) u x (freeLeftT n Fb Q) R dst.
Theorem path_stopT n Fb R Q d ds row t c :
 let ka:=level n in
 dP d=upperP ka ->
 shortPath d ds row t (balanceAt ka (17+8*Q) (2+2*Q)) ->
 freeAtT n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, c -[tm]->+ dst /\ atShortT n Fb R Q (d::ds) (row::t) dst.
Proof.
 intros ka E H F.
 destruct (open_upT _ _ _ _ _ _ F) as (u & x & Y & A & B & C & ->).
 pose proof (shortPath_sound _ _ _ _ _ H) as Run. unfold run_rows in Run.
 rewrite E in Run.
 destruct (Run u x Y B C (freeLeftT n Fb Q) R) as (dst & P & D).
 exists dst. split;[exact P|exists u,x;auto].
Qed.
