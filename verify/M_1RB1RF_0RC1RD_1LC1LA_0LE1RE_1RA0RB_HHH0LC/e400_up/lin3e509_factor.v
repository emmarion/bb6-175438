From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e35_kap lin3e35_hcr lin3e508_dist lin3e508_size lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma factor_five m j : factorY m j mod 5=1.
Proof.
 unfold factorY. replace (2*m+5)%nat with (2*m+4+1)%nat by lia.
 rewrite quad_plus. change (p4 1) with 4.
 replace (2*m+4)%nat with (2*(m+2))%nat by lia.
 rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia.
 change (4^Z.of_nat 2) with 16.
 rewrite (Z.mul_mod (1479*_) _ 5), (Z.mul_mod 1479 _ 5), (Z.mul_mod (16^_) 4 5) by lia.
 assert (A:forall x n:Z, x mod 5=1 -> 0<=n -> x^n mod 5=1).
 { intros x n X N. pattern n. apply natlike_ind;[reflexivity| |exact N].
   intros a H I. rewrite Z.pow_succ_r by lia. rewrite Z.mul_mod by lia. rewrite X,I. reflexivity. }
 rewrite (A 1021 (Z.of_nat (j-2)) eq_refl ltac:(lia)), (A 16 (Z.of_nat (m+2)) eq_refl ltac:(lia)). reflexivity.
Qed.
Lemma whole_amount ka m j : (1<=ka)%nat -> (2<=j<=m)%nat ->
 let f:=factorY m j in let w:=(ka+(8*m+12))%nat in
 exists x:N, 15*Z.of_N x=87*f-32+p4 ka*(30*f+320) /\ 4*Z.of_N x+28<p4 w.
Proof.
 intros K J f w.
 pose proof (factor_five m j) as V. fold f in V. rewrite Z.mod_eq in V by lia.
 pose proof (lK_Z ka K) as E. rewrite <-p4_eq in E.
 set (x:=29*(f/5)+25+64*Z.of_N (lK ka)+2*p4 ka*f).
 assert (L:15*x=87*f-32+p4 ka*(30*f+320)) by (unfold x;ring_simplify;lia).
 pose proof (factor_fits ka m j J) as (_ & _ & A & B).
 fold f w in A,B. exists (Z.to_N x). rewrite Z2N.id by lia.
 pose proof (quad_le 6 w ltac:(unfold w;lia)) as D. change (p4 6) with 4096 in D. lia.
Qed.
