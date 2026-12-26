From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e110_c0 lin3e555_order lin3e573_order lin3e579_speed lin3e267_class lin3e35_kap.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cancel_value d c j v :
 Z.Even (dlam d) -> capital d c mod mZ j=0 -> capital d v mod mZ j=0 ->
 v mod mZ j=c mod mZ j.
Proof.
 intros [b B] H A. pose proof (mZ_pos j) as U.
 assert (W:((dlam d-1)*(v-c)) mod mZ j=0).
 { replace ((dlam d-1)*(v-c)) with (capital d v-capital d c) by (unfold capital,vL;ring).
   rewrite Zminus_mod,A,H,Z.sub_diag,Zmod_0_l. reflexivity. }
 assert (J:Z.odd (dlam d-1)=true) by (apply Z.odd_spec;exists (b-1);lia).
 pose proof (odd_cancel _ _ (S j) J W) as V. change ((v-c) mod mZ j=0) in V.
 replace v with (v-c+c) by ring. rewrite Z.add_mod,V,Z.add_0_l,Z.mod_mod by lia. reflexivity.
Qed.
Lemma at_width k i cl h a b w r u l j :
 let d:=descriptor k i cl h a b w in
 (3<=k)%nat -> (2*S j<=PbK k)%nat -> LvD d -> (l<=u)%nat ->
 (S j<=speed (S i)*(u-l))%nat ->
 valueAt d r u l mod mZ j=cT k (S i) mod mZ j.
Proof.
 intros d K H D U A.
 apply (cancel_value d _ _ _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k j (S i) K H).
 - rewrite mass_mark by assumption. unfold gainAt. rewrite <-Z.mul_assoc.
   pose proof (scale_age (S i) (u-l) j (capital d r) A) as B.
   change ((dlam d^Z.of_nat (u-l)*capital d r) mod mZ j=0) in B.
   rewrite Z.mul_mod,B,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos j);lia). reflexivity.
Qed.
