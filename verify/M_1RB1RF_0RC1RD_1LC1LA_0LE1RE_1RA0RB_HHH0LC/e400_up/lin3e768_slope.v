From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e302_slope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma charge_cut l A :
 16<=l -> 128<=A ->
 let m:=muL l in 32*((A+1+4*l)*m^2)<=A*(l*m^3).
Proof.
 intros L H m. assert (M:3*l<=m) by (unfold m,muL;lia).
 assert (W:32*(A+1+4*l)<=A*(l*m)).
 { assert (B:32+2*l<=l*m) by nia.
   pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) B). nia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ (m^2) (Z.pow_nonneg m 2 ltac:(lia)) W).
 nia.
Qed.
Lemma wide_slope l A F :
 16<=l -> 128<=A -> 1<=F ->
 7*lamNext l*F*A*(l*muL l^3)<=4*slope l A F.
Proof.
 intros L H T. pose proof (charge_cut l A L H) as Cut.
 unfold slope. cbv zeta in Cut |- *. set (m:=muL l) in *.
 set (N:=lamNext l) in *. set (b:=l*m^3) in *. set (c:=(A+1+4*l)*m^2) in *.
 assert (M:3*l<=m) by (unfold m,muL;lia).
 assert (K:32<=N) by (unfold N,lamNext;fold m;nia).
 assert (C:A*m^2<=c) by (unfold c;nia).
 assert (J:0<=A*m^2) by nia.
 clearbody N m b c.
 assert (Y:0<=b) by nia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ N ltac:(lia) C) as C1.
 assert (B:32*(A*b-c)>=31*(A*b)) by lia.
 assert (U:31*N<=32*(N-1)) by lia.
 pose proof (Z.mul_le_mono_nonneg_r _ _ (A*b-c) ltac:(nia) U) as U1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ N ltac:(lia) (Z.ge_le _ _ B)) as B1.
 assert (V:N*(A*b)<=N*F*(A*b)) by nia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ F ltac:(lia) U1) as H0.
 pose proof (Z.mul_le_mono_nonneg_l _ _ F ltac:(lia) B1) as H1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ N ltac:(lia) Cut) as CC.
 assert (Z0:0<=N*m) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Z1:0<=N*A*b) by (repeat apply Z.mul_nonneg_nonneg;lia).
 clear -H0 H1 CC C1 V Z0 Z1 C J Y.
 ring_simplify in H0. ring_simplify in H1. ring_simplify in CC. ring_simplify in C1. ring_simplify in V. ring_simplify in Z0. ring_simplify in Z1. ring_simplify. lia.
Qed.
