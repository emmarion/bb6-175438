From L3 Require lin3e20_zone lin3e223_place lin3e224_cross lin3e229_hit lin3e28_cert lin3e35_kap lin3e482_checkwin lin3e504_age lin3e504_hist lin3e507_bit lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_hist lin3e223_place lin3e229_hit lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e35_kap lin3e229_hit lin3e482_checkwin lin3e224_cross lin3e504_age lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e507_bit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt.
Definition charge ka d w :=
 (-15*sizeZ ka-26-lowAge ka d (S d) w-4*lowAge ka (S d) (S d) w) mod p4 w.
Definition realHit ka d u :=
 hitY (upperP ka) (aged ka (S d) (due ka d)) (aged ka (S d) (due ka (S d))) u.
Lemma hit_low P w b c u :
 (w<=P)%nat ->
 hitY P b c u mod p4 w=(-15*Z.of_nat P-26-b-4*c) mod p4 w.
Proof.
 intro W. unfold hitY. rewrite p4_eq.
 replace (4^Z.of_nat P) with (4^(Z.of_nat P-Z.of_nat w)*4^Z.of_nat w)
   by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 replace (4^(Z.of_nat P-Z.of_nat w)*4^Z.of_nat w*(32+128*(u-b))-15*Z.of_nat P-26-b-4*c)
   with ((-15*Z.of_nat P-26-b-4*c)+(4^(Z.of_nat P-Z.of_nat w)*(32+128*(u-b)))*4^Z.of_nat w)
   by ring.
 rewrite Z.mod_add by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma combine_mod y a b x z m :
 a mod m=x mod m -> b mod m=z mod m ->
 (y-a-4*b) mod m=(y-x-4*z) mod m.
Proof.
 intros E F. rewrite Zminus_mod,(Zminus_mod y a),<-(Zmult_mod_idemp_r b),E,F.
 rewrite Zmult_mod_idemp_r,<-(Zminus_mod y x),<-Zminus_mod. reflexivity.
Qed.
Theorem charge_value ka d w u : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 realHit ka d u mod p4 w=charge ka d w.
Proof.
 intros K W. unfold realHit,charge. rewrite hit_low by (unfold upperP,Pnx,PK;lia).
 rewrite size_value by lia. apply combine_mod;apply age_mod;assumption.
Qed.
Definition accepts ka d a h k :=
 wquick (Z.to_N (2*sizeZ ka+4)) a h k (Z.to_N (charge ka d (S h))).
Theorem charge_window ka d a h k u :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat -> 0<=realHit ka d u ->
 winC (qHigh ka) a h k (Z.to_N (realHit ka d u) mod 4^N.of_nat (S h))=accepts ka d a h k.
Proof.
 intros K H R. unfold accepts. rewrite numeric_width.
 assert (A:N.of_nat (qHigh ka)=Z.to_N (2*sizeZ ka+4)).
 { rewrite <-size_value by lia. unfold qHigh. lia. }
 rewrite A. f_equal. rewrite <-(charge_value ka d _ u K H),p4_eq.
 apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z,Z2N.id by exact R.
 rewrite Z2N.id;[reflexivity|apply Z.mod_pos_bound;apply Z.pow_pos_nonneg;lia].
Qed.
