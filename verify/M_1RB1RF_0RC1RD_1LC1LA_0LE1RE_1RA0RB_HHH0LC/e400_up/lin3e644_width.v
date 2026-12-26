From L3 Require lin3e27_geo lin3e39_inst lin3e508_dist lin3e555_order lin3e573_order lin3e579_speed lin3e584_plan lin3e584_row lin3e585_unit lin3e622_link lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lamNext lamT kapT lin3e305_room.row_scale.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
From L3 Require Import lin3e555_order.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e573_order lin3e584_row lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque capital lin3e570_row.rowPrice lin3e566_weight.childWeight.
From L3 Require Import lin3e622_link lin3e584_plan lin3e585_unit lin3e579_speed lin3e508_dist lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Definition deep_div i V := (p4 (2*speed i)|V).
Lemma inherit_div i V h F :
 deep_div i V -> (h=3 \/ h=5)%nat ->
 deep_div (S i) (F*(gainAt (lamT i) (h-1) (h/2-1)*V)).
Proof.
 intros [a A] H. destruct (scale_fours i) as [q Q]. rewrite <-p4_eq in Q.
 unfold deep_div. replace (2*speed (S i))%nat with (speed i+speed i+2*speed i)%nat
   by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
 rewrite quad_plus,(quad_plus (speed i)),A. unfold gainAt.
 destruct H as [->| ->].
 - change (Z.of_nat (3/2-1)) with 0. change (Z.of_nat (3-1-(3/2-1))) with 2.
   exists (F*q^2*a). rewrite Q. ring.
 - change (Z.of_nat (5/2-1)) with 1. change (Z.of_nat (5-1-(5/2-1))) with 3.
   exists (F*muL (lamT i)*q^3*p4 (speed i)*a). rewrite Q. ring.
Qed.
Lemma div_width i V t h :
 deep_div i V -> (S h<=speed i*t+2*speed i)%nat ->
 (lamT i^Z.of_nat t*V) mod mZ h=0.
Proof.
 intros [a A] H. destruct (scale_fours i) as [q Q].
 apply Z.mod_divide;[unfold mZ;apply Z.pow_nonzero;lia|].
 exists (q^Z.of_nat t*a*4^(Z.of_nat (speed i*t+2*speed i)-Z.of_nat (S h))).
 unfold mZ. rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia.
 rewrite Z.sub_add. rewrite A,p4_eq,Q,Z.pow_mul_l,Nat2Z.inj_add,Z.pow_add_r by lia.
 rewrite (Nat2Z.inj_mul (speed i) t),(Z.pow_mul_r 4 (Z.of_nat (speed i))) by lia. ring.
Qed.
Lemma fifth_width k : (7<=k)%nat ->
 deep_div 4 (capital (profile k 1) (amount k 1)).
Proof.
 intro K. pose proof (proj1 (proj2 (first_three k K))) as V.
 pose proof (proj2 (width15 255 _ _ V) ltac:(change (256<=377)%nat;lia)) as H.
 apply Z.mod_divide in H;[|unfold mZ;apply Z.pow_nonzero;lia].
 unfold deep_div. rewrite p4_eq. exact H.
Qed.
