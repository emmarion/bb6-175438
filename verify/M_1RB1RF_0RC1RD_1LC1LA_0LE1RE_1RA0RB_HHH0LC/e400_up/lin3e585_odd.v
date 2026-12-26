From Coq Require Import Lia ZArith Arith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e41_fin lin3e302_slope lin3e302_pure lin3e516_order lin3e566_weight lin3e579_speed lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mu_odd l : odd_at 0 (muL l).
Proof. exists (2*l-2). change (p4 0) with 1. unfold muL. ring. Qed.
Lemma even_slope l a F : Z.Even l -> Z.Even a -> odd_at 0 (slope l a F).
Proof.
 intros [t T] [b B]. set (m:=muL l).
 destruct (mu_odd l) as [u E]. change (p4 0) with 1 in E. fold m in E.
 assert (M:m^2=1+2*(2*u+2*u^2)) by (rewrite E;ring).
 unfold slope. fold m. set (L:=lamNext l).
 exists ((L-1)*F*(a*(l*m^3)-(a+1+4*l)*m^2)+t*m^3+
   (b+2*l)*m^2+(2*u+2*u^2)+L*(2*m-b*m^2)).
 change (p4 0) with 1. rewrite T,B,M. ring.
Qed.
Lemma factor_odd_all P l : Z.Even l -> odd_at 0 (factor P l).
Proof.
 intro E. unfold factor,multiplier. apply odd_unit.
 - unfold spread. apply odd_unit.
   + exists (2*l). change (p4 0) with 1. ring.
   + destruct E as [t T]. exists (t*muL l). change (p4 0) with 1. rewrite T. ring.
 - apply even_slope;[exact E|exists (64*4^Z.of_nat P);ring].
Qed.
Theorem scale_digit i : odd_at (speed i) (lamT i).
Proof.
 induction i as [|i IH];[exists 521220;reflexivity|].
 rewrite lamT_S. unfold lamNext. rewrite Z.pow_2_r.
 replace (speed (S i)) with (speed i+speed i)%nat by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
 apply odd_times;rewrite Z.mul_comm;apply odd_unit;[apply mu_odd|exact IH|apply mu_odd|exact IH].
Qed.
Lemma power_digit i t : odd_at (speed i*t) (lamT i^Z.of_nat t).
Proof.
 induction t as [|t H];[rewrite Nat.mul_0_r;exists 0;reflexivity|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (speed i*S t)%nat with (speed i+speed i*t)%nat by lia.
 exact (odd_times _ _ _ _ (scale_digit i) H).
Qed.
Theorem transfer_digit P i x n :
 odd_at n (15*x) -> odd_at (speed i*3+n) (15*childWeight P (lamT i) x).
Proof.
 intro X. unfold childWeight.
 rewrite (Z.mul_comm (factor _ _) _),Z.mul_assoc,Z.mul_comm.
 apply odd_unit;[exact (factor_odd_all _ _ (scale_even i))|].
 rewrite (Z.mul_comm (muL _) _),Z.mul_assoc,Z.mul_comm.
 apply odd_unit;[apply mu_odd|].
 rewrite (Z.mul_comm (lamT i^3)),Z.mul_assoc,Z.mul_comm.
 exact (odd_times _ _ _ _ (power_digit i 3) X).
Qed.
