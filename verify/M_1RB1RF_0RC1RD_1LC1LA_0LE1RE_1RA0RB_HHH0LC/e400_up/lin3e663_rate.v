From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e27_geo lin3e39_inst lin3e555_order lin3e573_order.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition retreat i := match i with 0%nat=>17%nat | S j=>(73*4^j)%nat end.
Lemma retreat_bound i : 4^Z.of_nat (retreat i)<=lamT i.
Proof.
 destruct i as [|i];[vm_compute;discriminate|].
 induction i as [|i IH];[vm_compute;discriminate|].
 replace (retreat (S (S i))) with (retreat (S i)*4)%nat
   by (unfold retreat;rewrite Nat.pow_succ_r';ring).
 rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia. change (Z.of_nat 4) with 4.
 change (lamT (S (S i))) with (lamNext (lamT (S i))).
 set (l:=lamT (S i)) in *.
 assert (H:1<=4^Z.of_nat (retreat (S i))) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (retreat (S i))) ltac:(lia) ltac:(lia));lia).
 transitivity (l^4);[apply Z.pow_le_mono_l;lia|].
 replace (l^4) with ((l*l)^2) by ring. unfold lamNext.
 apply Z.pow_le_mono_l;unfold muL;nia.
Qed.
Lemma step_gain l u h m :
 2<=l -> (m<=h<=u)%nat -> 4^Z.of_nat (h-m)<=l ->
 gainAt l u h<=gainAt l (S u) m.
Proof.
 intros L [M H] G. unfold gainAt.
 replace (S u-m)%nat with (1+(h-m)+(u-h))%nat by lia.
 replace (Z.of_nat h) with (Z.of_nat m+Z.of_nat (h-m)) at 1 by lia.
 rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
 rewrite Z.pow_1_r,!Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
 transitivity (4^Z.of_nat (h-m)*l^Z.of_nat (h-m)).
 - rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. unfold muL. lia.
 - apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact G].
Qed.
Lemma advance_money d r u h i :
 LvD d -> 0<=capital d r -> dlam d=lamT i -> (h<=u)%nat ->
 valueAt d r u h<=valueAt d r (S u) (h-retreat i).
Proof.
 intros D B E H.
 pose proof (proj1 (proj2 D)) as L.
 assert (T:4^Z.of_nat (h-(h-retreat i))<=dlam d).
 { rewrite E. eapply Z.le_trans;[|exact (retreat_bound i)]. apply Z.pow_le_mono_r;lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B (step_gain (dlam d) u h (h-retreat i) L ltac:(lia) T)) as W.
 rewrite <-!mass_mark in W by (exact D || lia).
 unfold capital,vL in W. nia.
Qed.
