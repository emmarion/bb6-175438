From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_gate lin3e304_many lin3e549_second lin3e549_normal lin3e549_curve.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition extraBits u := 5*Z.of_nat (u/2/3).
Lemma triple_lift : 2^5*lam3^3<=muL lam3^3.
Proof. vm_compute. discriminate. Qed.
Lemma high_scale : 2<=lam3<=2^148.
Proof. split;vm_compute;discriminate. Qed.
Local Opaque lam3.
Lemma extra_power a b :
 (2^5)^Z.of_nat a*lam3^Z.of_nat (3*a+b)<=muL lam3^Z.of_nat (3*a+b).
Proof.
 pose proof high_scale as [L _].
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,!Z.pow_add_r by lia.
 rewrite !Z.pow_mul_r by lia. change (Z.of_nat 3) with 3.
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia.
 apply Z.mul_le_mono_nonneg.
 - apply Z.pow_nonneg. apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - apply Z.pow_le_mono_l. split;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact triple_lift].
 - apply Z.pow_nonneg;lia.
 - apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma pay_growth u :
 2^extraBits u*lam3^Z.of_nat (u/2)<=muL lam3^Z.of_nat (u/2).
Proof.
 unfold extraBits. rewrite Z.pow_mul_r by lia.
 pose proof (extra_power (u/2/3) (u/2 mod 3)) as H.
 rewrite <-(Nat.div_mod (u/2) 3 ltac:(lia)) in H. exact H.
Qed.
Local Opaque regularPrice.
Theorem extra_cost ka u :
 (6<=ka)%nat -> accepts ka u ->
 2^extraBits u*regularPrice ka u<threshold ka 1.
Proof.
 intros K H. unfold accepts,priceTest in H.
 pose proof (proj1 high_scale) as L.
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ (Z.pow_pos_nonneg lam3 (Z.of_nat (u/2)) ltac:(lia) ltac:(lia)))).
 rewrite Z.mul_assoc,(Z.mul_comm (_^_) (2^_)).
 eapply Z.le_lt_trans;[apply Z.mul_le_mono_nonneg_r;[|exact (pay_growth u)]|exact H].
 change (0<=lam3^Z.of_nat u*basePrice ka).
 apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|pose proof (base_positive _ K);lia].
Qed.
