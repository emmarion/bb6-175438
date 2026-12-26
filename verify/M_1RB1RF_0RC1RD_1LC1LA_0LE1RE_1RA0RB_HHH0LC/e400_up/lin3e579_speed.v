From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition speed i := (8*2^i)%nat.
Lemma scale_fours i : (4^Z.of_nat (speed i) | lamT i).
Proof.
 induction i as [|i IH].
 - exists 1042441. reflexivity.
 - rewrite lamT_S. destruct IH as [q Q].
   replace (speed (S i)) with (speed i+speed i)%nat by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
   rewrite Nat2Z.inj_add,Z.pow_add_r by lia.
   exists ((q*muL (lamT i))^2). unfold lamNext. rewrite Q. ring.
Qed.
Lemma scale_even i : Z.Even (lamT i).
Proof.
 destruct (scale_fours i) as [q E]. assert (H:(1<=speed i)%nat).
 { pose proof (Nat.pow_nonzero 2 i ltac:(lia)). unfold speed. lia. }
 exists (q*2*4^(Z.of_nat (speed i)-1)).
 rewrite E. replace (Z.of_nat (speed i)) with (Z.succ (Z.of_nat (speed i)-1)) at 1 by lia.
 rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma scale_age i t h r :
 (S h<=speed i*t)%nat -> (lamT i^Z.of_nat t*r) mod mZ h=0.
Proof.
 intro H. destruct (scale_fours i) as [q E].
 apply Z.mod_divide;[pose proof (mZ_pos h);lia|].
 exists (q^Z.of_nat t*r*4^(Z.of_nat (speed i*t)-Z.of_nat (S h))).
 unfold mZ. rewrite E,Z.pow_mul_l,<-Z.pow_mul_r,<-Nat2Z.inj_mul by lia.
 rewrite <-(Z.mul_assoc (q^Z.of_nat t*r)),<-Z.pow_add_r by lia.
 replace (Z.of_nat (speed i*t)-Z.of_nat (S h)+Z.of_nat (S h)) with (Z.of_nat (speed i*t)) by lia. ring.
Qed.
