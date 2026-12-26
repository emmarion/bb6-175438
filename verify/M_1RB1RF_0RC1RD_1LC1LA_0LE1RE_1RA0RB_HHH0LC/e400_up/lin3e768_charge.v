From L3 Require lin3b1_jump.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e768_slope lin3e20_zone lin3e38_sz lin3e35_hcr lin3e227_upper.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma scale_next P :
 4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4 /\
 4^Z.of_nat (2*P+5)=1024*(4^Z.of_nat P)^2.
Proof.
 split.
 - unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by lia.
   rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
 - replace (Z.of_nat (2*P+5)) with (5+Z.of_nat P*2) by lia.
   rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma spread_scale l : spread l*(l-1)=lamNext l-1.
Proof. unfold spread,lamNext,muL. ring. Qed.
Definition lastFactor l:=lamNext l*(l*muL l^3).
Theorem carry_charge P l k x V :
 16<=l -> 0<=k -> 0<=V -> 4*4^Z.of_nat P<=x ->
 vL l k x=lastFactor l*V ->
 14*(lamNext l-1)*4^Z.of_nat (Pnx P)<=factor P l*V.
Proof.
 intros L H Y B E. destruct (scale_next P) as [C D].
 unfold factor,multiplier. rewrite C,D.
 set (X:=4^Z.of_nat P) in *.
 assert (U:1<=X) by (apply (Z.pow_le_mono_r 4 0);lia).
 assert (N:0<=spread l) by (unfold spread,muL;repeat apply Z.mul_nonneg_nonneg;nia).
 pose proof (wide_slope l (128*X) (1024*X^2) L ltac:(lia) ltac:(nia)) as S0.
 assert (A:4*X*(l-1)<=lastFactor l*V) by (rewrite <-E;unfold vL;nia).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (spread l*V) (Z.mul_nonneg_nonneg _ _ N Y) S0) as M.
 assert (T:0<=7*1024*128*X^3*spread l) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact N]).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ T A) as Q.
 unfold lastFactor in Q. rewrite <-spread_scale.
 clear -Q M. ring_simplify in Q. ring_simplify in M. ring_simplify. lia.
Qed.
Theorem enough_charge P L k r :
 RegSz P -> 16<=L -> k<=L*4^Z.of_nat P ->
 14*(L-1)*4^Z.of_nat P<=vL L k r -> tollL P<=r.
Proof.
 intros R K H C. unfold vL in C. unfold tollL. rewrite (UK_R P R).
 pose proof (pow4_L P) as E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 assert (Q:0<4^Z.of_nat P) by (apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (L-1) ltac:(lia))).
 assert (A:3*(8*Z.of_N (lin3b1_jump.LpN P)-3*Z.of_nat P-4)<=32*4^Z.of_nat P) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (L-1) ltac:(lia) A).
 nia.
Qed.
