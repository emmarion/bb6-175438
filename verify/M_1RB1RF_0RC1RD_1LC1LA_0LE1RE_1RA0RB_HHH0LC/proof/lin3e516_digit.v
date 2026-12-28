From L3 Require Import d0_to_e18_cycle e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e27_to_e38_up e37_to_e127_toti
 e39_to_w48_pow e494_to_h10_route e495_to_e498_short e508_to_e510_size e89_to_e493_accept e9_to_e16_pi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e93_sweep.
Import lin3e92_crossz lin3e508_dist lin3e238_range lin3e39_inst lin3e516_order lin3e93_sweep.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lam3.
Lemma factor_odd a : odd_at 0 (weight3*(10+(lam2-1)*lift3 a)).
Proof.
 apply odd_unit.
 - exists ((weight3-1)/2). reflexivity.
 - unfold lift3. set (z:=20406767589488497980346791654850573).
   set (l:=lam2-1).
   exists ((10+l*z-1)/2+l*weight3*(182732400497555046890463549491728778925113917440000*a^3-
     20896530011330347792631814939585029120*a^2-4779283425571622499648064*a+546539307002)).
   change ((10+l*z-1)/2) with 697068788529319010665602195669713459748306942. change (p4 0) with 1. unfold l,z,lam2,slope3. ring.
Qed.
Lemma odd_width n x w : odd_at n x -> ((p4 w | x) <-> (w<=n)%nat).
Proof.
 intros [z ->]. split.
 - intros [b E]. destruct (le_dec w n) as [W|W];[exact W|].
   replace w with (S (n+(w-S n)))%nat in E by lia.
   rewrite quad_step,quad_plus in E.
   assert (1+2*z=b*4*p4 (w-S n)).
   { apply (Z.mul_reg_l _ _ (p4 n));[pose proof (quad_pos n);lia|].
     rewrite E. ring. }
   lia.
 - intro H. replace n with (w+(n-w))%nat by lia.
   rewrite quad_plus. exists (p4 (n-w)*(1+2*z)). ring.
Qed.
Lemma class_divides j l k c x :
 (k+(l-1)*c) mod mZ j=0 -> rel_prime 4 (15*(l-1)) ->
 (x mod mZ j=c mod mZ j <-> (mZ j | 15*vL l k x)).
Proof.
 intros C O. pose proof (mZ_pos j) as M.
 apply Z.mod_divide in C;[|lia].
 assert (R:15*vL l k x=15*(k+(l-1)*c)+15*(l-1)*(x-c)) by (unfold vL;ring).
 rewrite R. split.
 - intro E. apply Z.divide_add_r;[apply Z.divide_mul_r;exact C|].
   apply Z.divide_mul_r. exists (x/mZ j-c/mZ j).
   pose proof (Z.div_mod x (mZ j) ltac:(lia)). pose proof (Z.div_mod c (mZ j) ltac:(lia)).
   rewrite Z.mul_sub_distr_r. lia.
 - intro E.
   apply div_mod_eq;[exact M| |apply Z.mod_mod;lia].
   replace (x-c mod mZ j) with (x-c+c/mZ j*mZ j) by (pose proof (Z.div_mod c (mZ j) ltac:(lia));lia).
   apply Z.divide_add_r;[|apply Z.divide_mul_r;apply Z.divide_refl].
   apply (Gauss _ (15*(l-1))).
   + replace (15*(l-1)*(x-c)) with (15*(k+(l-1)*c)+15*(l-1)*(x-c)-15*(k+(l-1)*c)) by ring.
     apply Z.divide_sub_r;[exact E|apply Z.divide_mul_r;exact C].
   + apply rel_prime_sym. unfold mZ. apply rel_prime_Zpower_r;[lia|apply rel_prime_sym;exact O].
Qed.
Lemma multiplier_coprime : rel_prime 4 (15*(lam3-1)).
Proof. apply Zgcd_1_rel_prime. reflexivity. Qed.
