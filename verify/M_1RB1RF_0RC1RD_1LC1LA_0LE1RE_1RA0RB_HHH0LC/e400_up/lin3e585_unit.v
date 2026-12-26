From Coq Require Import Lia ZArith Arith.
From L3 Require Import lin3e9_inv lin3e110_c0 lin3e39_inst lin3e516_order lin3e516_digit lin3e579_speed lin3e585_odd lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma width15 h x n : odd_at n (15*x) ->
 (x mod mZ h=0 <-> (S h<=n)%nat).
Proof.
 intro V. rewrite <-(odd_width _ _ (S h) V),p4_eq.
 rewrite <-Z.mod_divide by (apply Z.pow_nonzero;lia).
 split.
 - intro A. change ((15*x) mod mZ h=0).
   rewrite Z.mul_mod,A,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos h);lia). reflexivity.
 - exact (odd_cancel 15 x (S h) eq_refl).
Qed.
Lemma scaled_width h x i n t : odd_at n (15*x) ->
 ((lamT i^Z.of_nat t*x) mod mZ h=0 <-> (S h<=speed i*t+n)%nat).
Proof.
 intro V. apply width15. rewrite (Z.mul_comm (lamT i^_)),Z.mul_assoc,Z.mul_comm.
 exact (odd_times _ _ _ _ (power_digit i t) V).
Qed.
