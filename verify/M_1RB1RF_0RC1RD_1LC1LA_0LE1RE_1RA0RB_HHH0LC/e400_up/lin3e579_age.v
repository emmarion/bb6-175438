From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e41_tow lin3e573_order lin3e579_class.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition enoughAge d r t :=
 ((dlam d^Z.of_nat t*capital d r) mod mZ (dh d)=0)%Z.
Definition alignedScan d r u :=
 forall j,j<=u/2 -> (valueAt d r u j mod mZ (dh d)=dc d)%Z.
Lemma age_grows d r t u :
 t<=u -> enoughAge d r t -> enoughAge d r u.
Proof.
 intros H T. unfold enoughAge in *.
 replace u with (u-t+t) by lia.
 rewrite Nat2Z.inj_add,Z.pow_add_r,<-Z.mul_assoc by lia.
 rewrite Z.mul_mod,T,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos (dh d));lia). reflexivity.
Qed.
Theorem youngest d r u :
 LvD d -> compatible d ->
 (alignedScan d r u <-> enoughAge d r (u-u/2)).
Proof.
 intros D C. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - intro A. exact (proj1 (age_iff d r u (u/2) D C ltac:(lia)) (A _ (le_n _))).
 - intros F j J. apply (proj2 (age_iff d r u j D C ltac:(lia))).
   exact (age_grows d r (u-u/2) (u-j) ltac:(lia) F).
Qed.
