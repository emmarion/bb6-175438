From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e304_many lin3e305_room lin3e305_weight lin3e302_test.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT row_scale threshold.
Theorem price_small ka i n a V E b :
 (3<=ka)%nat -> 0<=V -> 0<=b -> lamT i <= 2^b ->
 4+2*Z.of_nat n+b*Z.of_nat a<=E ->
 2^E*V<=row_scale ka i ->
 fits_weight (lamT i) (threshold ka i) V n a.
Proof.
 intros K H B D U W. pose proof (threshold_room ka i K) as T.
 pose proof (lamT_ge i) as L. set (l:=lamT i) in *.
 set (p:=2*Z.of_nat n) in *. set (q:=b*Z.of_nat a) in *.
 assert (P:0<=p) by (unfold p;lia). assert (Q:0<=q) by (unfold q;nia).
 assert (Y:2^p*2^q*V<threshold ka i).
 { assert (G:2^4*(2^p*2^q*V)<=row_scale ka i).
   { rewrite !Z.mul_assoc,<-!Z.pow_add_r by lia.
     eapply Z.le_trans;[|exact W]. apply Z.mul_le_mono_nonneg_r;[exact H|apply Z.pow_le_mono_r;lia]. }
   change (2^4) with 16 in G. lia. }
 unfold fits_weight. rewrite Z.mul_assoc.
 eapply Z.le_lt_trans with ((2^p*l^Z.of_nat n)*2^q*V).
 - apply Z.mul_le_mono_nonneg_r;[exact H|].
   apply Z.mul_le_mono_nonneg.
   + apply Z.pow_nonneg;unfold muL;lia.
   + exact (mu_growth l n L).
   + apply Z.pow_nonneg;lia.
   + unfold q. rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l;lia.
 - replace (2^p*l^Z.of_nat n*2^q*V) with (l^Z.of_nat n*(2^p*2^q*V)) by ring.
   apply Z.mul_lt_mono_pos_l;[apply Z.pow_pos_nonneg;lia|exact Y].
Qed.
