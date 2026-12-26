From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e35_kap lin3e35_hcr lin3e508_dist lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition factorY m j := 1479*1021^Z.of_nat (j-2)*p4 (2*m+5).
Lemma splitY ka i m j : (2<=j)%nat -> (i=m+2*j)%nat ->
 Yq ka i j=(87+30*p4 ka)*factorY m j.
Proof.
 intros J I. unfold Yq,cqK,lin3e83_law.uK,factorY.
 rewrite p2_pow,!p4_eq.
 replace (4*Z.of_nat i-6-8*Z.of_nat (j-2)) with (2*Z.of_nat (2*m+5)) by lia.
 rewrite Z.pow_mul_r by lia. change (2^2) with 4. ring.
Qed.
Lemma factor_size m j : (2<=j<=m)%nat ->
 1<=factorY m j /\ 65536*factorY m j<=p4 (8*m+12).
Proof.
 intro J. unfold factorY.
 pose proof (Z.pow_pos_nonneg 1021 (Z.of_nat (j-2)) ltac:(lia) ltac:(lia)).
 pose proof (quad_pos (2*m+5)).
 split;[nia|].
 assert (B:1021^Z.of_nat (j-2)<=p4 (5*(j-2))).
 { rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia. apply Z.pow_le_mono_l;lia. }
 apply Z.le_trans with (p4 (14+5*(j-2)+(2*m+5))).
 - rewrite (quad_plus (14+5*(j-2))), (quad_plus 14). change (p4 14) with 268435456. nia.
 - apply quad_le. lia.
Qed.
Lemma factor_fits ka m j : (2<=j<=m)%nat ->
 let x:=factorY m j in let a:=87*x-32 in let b:=30*x+320 in
 let r:=(8*m+12)%nat in
 0<=a /\ 2*a<=p4 r /\ 0<=a+p4 ka*b /\ 2*(a+p4 ka*b)<=p4 (ka+r).
Proof.
 intros J x a b r. destruct (factor_size _ _ J) as [A B]. fold x r in A,B.
 pose proof (quad_pos ka). rewrite quad_plus. unfold a,b. repeat split;nia.
Qed.
Lemma shift_bound m : (8<=m)%nat -> 240*Z.of_nat (8*m+12)<=p4 (2*m).
Proof.
 intro M. induction M as [|m M IH].
 - change (p4 (2*8)) with 4294967296. lia.
 - replace (2*S m)%nat with (S (S (2*m))) by lia. rewrite !quad_step. lia.
Qed.
Lemma full_bound ka r : (1<=ka)%nat -> (6<=r)%nat ->
 120*Z.of_nat (2+(PK ka-1))<=p4 (ka+r).
Proof.
 intros K R. rewrite quad_plus. pose proof (quad_le 6 r R) as H. change (p4 6) with 4096 in H.
 pose proof (quad_pos ka). pose proof (pK_l ka).
 pose proof (lK_Z ka K) as E. rewrite <-p4_eq in E.
 unfold PK,pK in *. nia.
Qed.
