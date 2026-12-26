From L3 Require lin3e238_poly lin3e238_range lin3e27_geo lin3e39_inst lin3e508_dist lin3e511_scale lin3e515_fund lin3e516_law lin3e516_order lin3e92_crossz lin3e93_sweep lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e92_crossz lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token.
From L3 Require Import lin3e508_dist lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due lin3e512_range.payout lin3e507_seq.fee.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e223_place.upperP lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token lin3e512_range.payout lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
From L3 Require Import lin3e515_fund lin3e238_poly lin3e238_range lin3e39_inst lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e504_age.aged lin3e504_hist.due lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e237_amount.budget3.
From L3 Require Import lin3e516_law lin3e516_order lin3e93_sweep.
From Coq Require Import Znumtheory Zpow_facts.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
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
Theorem remainder_digit ka d : (60<=ka)%nat -> (1<=d)%nat -> (spanT (S (S d))<=ka)%nat ->
 odd_at (25+8*d) (15*vL lam3 (kap3K ka) (remainder ka d)).
Proof.
 intros K D H. rewrite (full_amount ka d K D H),(triple_factor ka _ ltac:(lia)).
 rewrite (Z.mul_comm (weight3*_)),Z.mul_assoc,Z.mul_comm.
 exact (odd_unit _ _ _ (factor_odd _) (anchor_digit ka d K)).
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
