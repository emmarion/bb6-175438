From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e311_floor.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma spread_floor l : 2<=l -> 8*l^3<=spread l.
Proof.
 intro L. unfold spread.
 replace (8*l^3) with (4*l*(l*(2*l))) by ring.
 apply Z.mul_le_mono_nonneg;unfold muL;nia.
Qed.
Local Opaque spread slope lamNext.
Theorem factor_floor P l : 2<=l ->
 2^20*(4^Z.of_nat P)^3*l^3*lamNext l^2<=factor P l.
Proof.
 intro L. unfold factor,multiplier.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2).
 2:{ rewrite <- Z.pow_mul_r by lia. change 1024 with (4^5).
     rewrite <- Z.pow_add_r by lia. f_equal. lia. }
 set (x:=4^Z.of_nat P).
 assert (X:1<=x) by (apply (Z.pow_le_mono_r 4 0);lia).
 replace (2^20*x^3*l^3*lamNext l^2)
   with (8*l^3*(1024*x^2*(128*x)*lamNext l^2)) by ring.
 apply Z.mul_le_mono_nonneg.
 - apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - exact (spread_floor l L).
 - apply Z.mul_nonneg_nonneg;nia.
 - apply slope_floor;nia.
Qed.
