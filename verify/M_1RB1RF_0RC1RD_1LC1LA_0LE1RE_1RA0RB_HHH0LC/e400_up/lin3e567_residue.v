From L3 Require lin3e27_geo lin3e35_kap lin3e39_inst lin3e493_match lin3e522_origin lin3e522_turn lin3e538_size lin3e567_class lin3e567_pair lin3e567_size lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e493_match lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_origin lin3e522_turn lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque stretched.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque highAge lin3e229_hit.hitY.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e538_size lin3e39_inst lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e252_range.lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
From L3 Require Import lin3e567_pair lin3e567_class lin3e567_size lin3e93_sweep.
Local Open Scope Z_scope.
Lemma lifted_pair k a b j h :
 (60<=k)%nat -> (2*S h<=P0K k)%nat ->
 let y:=diagonalAge k a b j in let A:=muL (lamT 2)^Z.of_nat j*tilt k a b in
 exists u v,15*(baseShift k-y)=slopeBase k+A+u*mZ h /\
  15*vL (lamT 2) (kapT k 2) y= -(lamT 2-1)*A+v*mZ h.
Proof.
 intros K W. induction j as [|j IH].
 - cbv zeta. change (muL (lamT 2)^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
   exact (transferred_pair k a b h K W).
 - destruct IH as (u & v & E & V).
   exists (u-4*v),(muL (lamT 2)*v). cbv zeta.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc.
   exact (age_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Local Transparent stretched.
Theorem walk_residue k a b j h x :
 (60<=k)%nat -> (2*S h<=P0K k)%nat ->
 15*Z.of_N x=walkLow (2+2*a) b j+p4 k*walkHigh (2+2*a) b j ->
 diagonalAge k a b j mod mZ h=(baseShift k-Z.of_N x) mod mZ h.
Proof.
 intros K W X. destruct (lifted_pair k a b j h K W) as (u & v & E & _).
 apply (cancel15 _ _ _ u).
 replace (15*(baseShift k-Z.of_N x-diagonalAge k a b j)) with
    (15*(baseShift k-diagonalAge k a b j)-15*Z.of_N x) by ring.
 rewrite E,X. unfold walkLow,walkHigh,walkScale,scaled4,slopeBase,tilt,stretched,floorPart,variation. ring.
Qed.
