From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e768_slope lin3e20_zone lin3e768_charge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem floor_charge P l k x V :
 16<=l -> 0<=k -> 0<=V -> 4^Z.of_nat P<=8*x ->
 vL l k x=lastFactor l*V ->
 7*(lamNext l-1)*4^Z.of_nat (Pnx P)<=16*(factor P l*V).
Proof.
 intros L H Y B E. destruct (scale_next P) as [C D].
 unfold factor,multiplier. rewrite C,D.
 set (X:=4^Z.of_nat P) in *.
 assert (U:1<=X) by (apply (Z.pow_le_mono_r 4 0);lia).
 assert (N:0<=spread l) by (unfold spread,muL;repeat apply Z.mul_nonneg_nonneg;nia).
 pose proof (wide_slope l (128*X) (1024*X^2) L ltac:(lia) ltac:(nia)) as S0.
 assert (A:X*(l-1)<=8*(lastFactor l*V)) by (rewrite <-E;unfold vL;nia).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (spread l*V) (Z.mul_nonneg_nonneg _ _ N Y) S0) as M.
 assert (T:0<=7*1024*128*X^3*spread l) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact N]).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ T A) as Q.
 unfold lastFactor in Q. rewrite <-spread_scale.
 clear -Q M. ring_simplify in Q. ring_simplify in M. ring_simplify. lia.
Qed.
