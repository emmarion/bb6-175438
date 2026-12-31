(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import lin3e9_inv e83_to_e105_model.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e508_dist.
Import lin3e93_sweep.
Import lin3e9_inv.
Lemma quad_le a b : (a<=b)%nat -> p4 a<=p4 b.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma p4_split a b : (a<=b)%nat -> p4 b=p4 a*p4 (b-a).
Proof. intro H. rewrite <-lin3e93_sweep.p4plus. f_equal. lia. Qed.
Lemma p4_div a b : (a<=b)%nat -> (p4 a | p4 b).
Proof. intro H. rewrite (p4_split a b H). apply Z.divide_factor_l. Qed.
Lemma mZ_p4 j : mZ j=p4 (S j).
Proof. unfold mZ. rewrite p4_eq. reflexivity. Qed.
End lin3e508_dist.

Module lin3e508_size.
Import lin3e508_dist lin3e83_law lin3e93_sweep.
Definition factorY m j := 1479*1021^Z.of_nat (j-2)*p4 (2*m+5).
Lemma splitY ka i m j : (2<=j)%nat -> (i=m+2*j)%nat ->
 Yq ka i j=(87+30*p4 ka)*factorY m j.
Proof.
 intros J I. unfold Yq,cqK,lin3e83_law.uK,factorY.
 rewrite p2_pow,!p4_eq.
 replace (4*Z.of_nat i-6-8*Z.of_nat (j-2)) with (2*Z.of_nat (2*m+5)) by lia.
 rewrite Z.pow_mul_r by lia. change (2^2) with 4. ring.
Qed.
(* The powers in factorY need 2m+5 digits for the trailing zeroes
   and at most 5(j-2) for 1021^(j-2). Fourteen more cover 65536*1479. *)
Lemma factor_size m j r : (2<=j /\ 2*m+5*j+9<=r)%nat ->
 1<=factorY m j /\ 65536*factorY m j<=p4 r.
Proof.
 intro J. unfold factorY.
 pose proof (lin3e93_sweep.four_pos (2*m+5)).
 split;[nia|].
 assert (B:1021^Z.of_nat (j-2)<=p4 (5*(j-2))).
 { rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia. apply Z.pow_le_mono_l;lia. }
 apply Z.le_trans with (p4 (14+5*(j-2)+(2*m+5))).
 - rewrite (lin3e93_sweep.p4plus (14+5*(j-2))), (lin3e93_sweep.p4plus 14). change (p4 14) with 268435456. nia.
 - apply quad_le. lia.
Qed.
Lemma factor_fits ka m j : (2<=j<=2*m+1)%nat ->
 let x:=factorY m j in let a:=87*x-32 in let b:=30*x+320 in
 2*(a+p4 ka*b)<=p4 (ka+(12*m+14)).
Proof.
 intros J x a b. set (r:=(12*m+14)%nat). destruct (factor_size m j r ltac:(unfold r;lia)) as [A B]. fold x in A,B.
 pose proof (lin3e93_sweep.four_pos ka). rewrite lin3e93_sweep.p4plus. unfold a,b. nia.
Qed.
End lin3e508_size.

Module lin3e510_spans.
Import lin3e93_sweep.
Lemma scale_bound e : (6<=e)%nat -> 240*Z.of_nat e<=p4 e.
Proof. intro H. induction H;[change (p4 6) with 4096;lia|rewrite lin3e93_sweep.fourS;lia]. Qed.
End lin3e510_spans.
