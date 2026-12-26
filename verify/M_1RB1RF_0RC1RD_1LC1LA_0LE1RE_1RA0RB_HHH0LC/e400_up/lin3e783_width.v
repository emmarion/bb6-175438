From L3 Require lin3e270_range lin3e27_geo lin3e39_inst lin3e508_dist lin3e555_order lin3e579_speed lin3e581_range lin3e584_row lin3e592_base lin3e592_limit lin3e644_width lin3e93_sweep lin3e9_inv.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e270_range lin3e581_range lin3e584_row lin3e579_speed lin3e9_inv lin3e27_geo lin3e39_inst lin3e555_order lin3e508_dist lin3e644_width.
Import ListNotations.
From L3 Require Import lin3e592_limit lin3e592_base lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile lin3e584_plan.amount lamT kapT lin3e20_zone.Pnx p4.
Local Open Scope Z_scope.
Definition priorDiv i V := (p4 (2*speed i-7)|V).
Lemma prior_width i V t h :
 priorDiv i V -> (S h<=speed i*t+(2*speed i-7))%nat ->
 (lamT i^Z.of_nat t*V) mod mZ h=0.
Proof.
 intros [a A] H. destruct (scale_fours i) as [q Q].
 apply Z.mod_divide;[unfold mZ;apply Z.pow_nonzero;lia|].
 exists (q^Z.of_nat t*a*4^(Z.of_nat (speed i*t+(2*speed i-7))-Z.of_nat (S h))).
 unfold mZ. rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia.
 rewrite Z.sub_add. rewrite A,p4_eq,Q,Z.pow_mul_l,Nat2Z.inj_add,Z.pow_add_r by lia.
 rewrite (Nat2Z.inj_mul (speed i) t),(Z.pow_mul_r 4 (Z.of_nat (speed i))) by lia. ring.
Qed.
Local Open Scope nat_scope.
Lemma prior_lock k z u v :
 k<lock z u -> u<=v ->
 S (childH k (rowIndex z))<=speed (S (rowIndex z))*(v-v/2)+(2*speed (S (rowIndex z))-7).
Proof.
 intros K U. unfold lock in K. unfold childH,span.
 pose proof (speed_room z) as T.
 assert (A:u/2<=v-v/2) by (pose proof (Nat.Div0.mul_div_le u 2);pose proof (Nat.Div0.mul_div_le v 2);lia).
 pose proof (Nat.mul_le_mono_l _ _ (speed (S (rowIndex z))) A).
 rewrite Nat.mul_add_distr_l in K. unfold rowIndex in *. lia.
Qed.
Lemma restore_div i V F :
 priorDiv i V ->
 deep_div (S i) (F*(gainAt (lamT i) 4 1*V)).
Proof.
 intros [a A].
 destruct (scale_fours i) as [q Q]. rewrite <-p4_eq in Q.
 unfold deep_div. unfold gainAt.
 change (Z.of_nat (4-1)) with 3%Z. change (Z.of_nat 1) with 1%Z.
 exists (F*muL (lamT i)*q^3*a*p4 (speed i-7))%Z.
 rewrite Z.pow_1_r,A,Q.
 replace (2*speed (S i)) with (speed i+speed i+speed i+speed i)
   by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
 replace (2*speed i-7) with (speed i-7+speed i)
   by (pose proof (Nat.pow_nonzero 2 i ltac:(lia));unfold speed;lia).
 rewrite !quad_plus. ring.
Qed.
