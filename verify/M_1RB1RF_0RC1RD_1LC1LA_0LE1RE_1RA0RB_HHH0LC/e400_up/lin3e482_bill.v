From L3 Require lin3e17_law.
From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e220_merge lin3e481_mod lin3e333_return lin3e42_fast lin3e335_money lin3e335_after lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma factor4 w q : (w<=q)%nat ->
 exists z, 4^Z.of_nat q=p4 w*z.
Proof.
 intro K. destruct (drop_term _ _ 1 K) as [z Z]. exists z.
 rewrite Z.mul_1_r,p4_eq in Z. assumption.
Qed.
Lemma bill_part ka i j w :
 (3<=ka)%nat -> (w<=PK ka)%nat ->
 exists z,15*billM ka i j=90*Z.of_nat (PK ka)+104+p4 w*z.
Proof.
 intros K W. rewrite <-fast_bill_eq by exact K.
 unfold fast_bill. rewrite fastE_eq,scaled_eq. unfold PEf,psiE0f. rewrite cKf_eq.
 set (n:=PK ka) in *.
 destruct (factor4 w n W) as [u A].
 destruct (factor4 w (S n) ltac:(lia)) as [v B].
 destruct (factor4 w (2*S n-3) ltac:(unfold n,PK in *;lia)) as [r C].
 pose proof (lin3e17_law.cK_closed n) as F.
 replace (16^Z.of_nat (S n)) with (4^Z.of_nat (S n)*4^Z.of_nat (S n))
   in F by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite B in F. rewrite A,C.
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_succ.
 change (Z.of_nat 2) with 2.
 exists (15*(128*u*fastR ka i j - 32*u*(KRf n+Cwf n)+2048*r)
      +32*(8*p4 w*v*v-30*v)).
 ring_simplify. ring_simplify in F. lia.
Qed.
