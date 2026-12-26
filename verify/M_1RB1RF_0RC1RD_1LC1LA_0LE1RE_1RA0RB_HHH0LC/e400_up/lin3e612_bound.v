From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_frzv lin3e107_sweep lin3e123_tg lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cost1 q := (4*(mvn (2*q) q+1)+12*q)%nat.
Lemma mvn_margin q p : (64<=p)%nat -> (q<=3*(S p))%nat ->
 2*Z.of_nat (cost1 q)+64*Z.of_nat q+200<=p4 p.
Proof.
 intros P Q. pose proof (pow4_grow p P) as B.
 assert (X: (Z.of_nat q+1)^4<=(3*(Z.of_nat p+2))^4)
  by (apply Z.pow_le_mono_l;lia).
 unfold cost1. rewrite Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_add,<-mvn_Z,Nat2Z.inj_mul.
 unfold mvnZ. change (Z.of_nat 4) with 4. change (Z.of_nat 2) with 2.
 change (Z.of_nat 12) with 12. change (Z.of_nat 1) with 1.
 change (2^43) with 8796093022208 in B.
 ring_simplify in B. ring_simplify in X. ring_simplify. nia.
Qed.
