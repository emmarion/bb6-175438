From L3 Require lin3e20_zone lin3e223_place lin3e229_hit lin3e35_kap lin3e493_match lin3e507_bill lin3e514_deficit lin3e522_origin lin3e522_turn lin3e534_residue lin3e534_size lin3e555_age lin3e555_pair lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e507_bill lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_origin lin3e522_turn lin3e514_deficit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque stretched.
From L3 Require Import lin3e534_size lin3e229_hit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque highAge hitY.
From L3 Require Import lin3e534_residue lin3e555_pair lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent stretched.
Lemma age_bill ka a j h :
 (60<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let d:=(2+2*a)%nat in
 exists u,15*(skew ka-ageValue ka a j)=ageSmall d j+p4 ka*ageHigh d j+u*mZ h.
Proof.
 intros K W d. destruct (history_pair ka a j h K W) as (u & v & E & _).
 exists u. rewrite E. unfold d,ageSmall,ageHigh,stretched,floorPart,variation. ring.
Qed.
Theorem bill_residue ka a j x h w y :
 (60<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 (exists z, crossAge (2+2*a) j=w+z*mZ h) ->
 15*y=(32285+87*w)+p4 ka*(160000+30*w) ->
 hitY (upstairs ka) (ageValue ka a j) (ageValue ka (S a) j) x mod mZ h=y mod mZ h.
Proof.
 intros K W [z B] Y.
 destruct (age_bill ka a j h K W) as [u E].
 destruct (age_bill ka (S a) j h K W) as [v F].
 replace (2+2*S a)%nat with (2+2*a+2)%nat in F by lia.
 change (mZ h) with (4^Z.of_nat (S h)) in *.
 rewrite <-(p4_eq (S h)),hit_low by (unfold upstairs,upperP,Pnx,PK;lia).
 rewrite p4_eq. apply (cancel15 _ _ _ (-u-4*v-z*(87+30*p4 ka))).
 set (d:=(2+2*a)%nat) in *.
 assert (R:baseLo d j+p4 ka*baseHi d j=15*y+z*mZ h*(87+30*p4 ka)).
 { unfold baseLo,baseHi. rewrite B,Y. unfold mZ;ring. }
 destruct (low_terms d j) as [A C]. rewrite A,C in R.
 unfold skew,mZ in *. ring_simplify in R. ring_simplify in E. ring_simplify in F. ring_simplify. lia.
Qed.
