From L3 Require lin3e20_zone lin3e223_place lin3e224_cross lin3e229_hit lin3e28_cert lin3e35_kap lin3e482_checkwin lin3e504_age lin3e507_bill lin3e507_bit lin3e93_sweep lin3h15_base lin3h15_e504_hist lin3h16_e507_bit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e229_hit lin3e93_sweep.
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
From L3 Require Import lin3e507_bill lin3h15_base lin3h15_e504_hist lin3h16_e507_bit.
Section Line.
Context {LINE_ : Line}.
Local Notation age_mod := (@lin3h16_e507_bit.age_mod LINE_).
Definition charge ka d w :=
 (-15*sizeZ ka-26-lowAge ka d (S d) w-4*lowAge ka (S d) (S d) w) mod p4 w.
Definition realHit ka d u :=
 hitY (upperP ka) (aged ka (S d) (due ka d)) (aged ka (S d) (due ka (S d))) u.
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
End Line.
