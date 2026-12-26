From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e41_tow lin3e110_c0 lin3e495_odd lin3e555_order lin3e573_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition compatible d :=
 Z.Even (dlam d) /\ (0<=dc d<mZ (dh d)) /\ capital d (dc d) mod mZ (dh d)=0.
Lemma congruent_mark d x :
 compatible d -> (x mod mZ (dh d)=dc d <-> capital d x mod mZ (dh d)=0).
Proof.
 intros [[b B] [R H]]. set (m:=mZ (dh d)) in *.
 assert (U:0<m) by (unfold m,mZ;apply Z.pow_pos_nonneg;lia).
 replace (capital d x) with ((dlam d-1)*(x-dc d)+capital d (dc d)) by (unfold capital,vL;ring).
 rewrite Z.add_mod,H,Z.add_0_r,Z.mod_mod by lia.
 split.
 - intro A. rewrite Z.mul_mod,(Zminus_mod x (dc d) m),A,(Z.mod_small _ _ R),Z.sub_diag,Zmod_0_l,Z.mul_0_r,Zmod_0_l by lia. reflexivity.
 - intro A. assert (J:Z.odd (dlam d-1)=true) by
     (apply Z.odd_spec;exists (b-1);lia).
   pose proof (odd_cancel _ _ (S (dh d)) J A) as V. change ((x-dc d) mod m=0) in V.
   replace x with (x-dc d+dc d) by ring.
   rewrite Z.add_mod,V,Z.add_0_l,Z.mod_mod,Z.mod_small by lia. reflexivity.
Qed.
Lemma age_iff d r u j :
 LvD d -> compatible d -> (j<=u)%nat ->
 (valueAt d r u j mod mZ (dh d)=dc d <->
  (dlam d^Z.of_nat (u-j)*capital d r) mod mZ (dh d)=0).
Proof.
 intros D C J. rewrite congruent_mark by exact C. rewrite mass_mark by assumption.
 unfold gainAt. rewrite <-Z.mul_assoc.
 split.
 - apply odd_cancel. apply Z.odd_spec,odd_power. exists (2*dlam d-2). unfold muL. ring.
 - intro B. rewrite Z.mul_mod,B,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos (dh d));lia).
   reflexivity.
Qed.
