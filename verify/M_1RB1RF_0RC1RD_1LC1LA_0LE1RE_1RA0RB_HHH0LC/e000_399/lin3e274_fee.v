From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e19_cert lin3e27_law.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e34_tr lin3e229_hit lin3e230_cost lin3e237_value lin3e38_sz lin3e39_sz lin3e42_fast lin3e257_div lin3e20_zone lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e274_return lin3e274_gap lin3e38_lvk lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition overhead P v :=
 4+MRof P v+Z.of_nat (debc (2*P+3))+U16' P.
Lemma overhead_pos P v : RegA P -> 0<=v -> 0<overhead P v.
Proof.
 intros R V. destruct (cost_child P R) as (_ & U & _).
 destruct R as (A & C & _). pose proof (proj1 A) as B.
 unfold overhead,MRof. rewrite (psiE0_R P A C).
 pose proof (OG_R P A). pose proof (OGPE_R P A).
 pose proof (L_A P A). pose proof (n_A P A). pose proof (A_big P A).
 set (a:=4^Z.of_nat P) in *.
 assert (X:4*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (Y:0<=128*a*v) by (apply Z.mul_nonneg_nonneg;lia).
 lia.
Qed.
Lemma exact_gap P v b : RegA P -> 0<thirdGap P (savedGap P v b) ->
 thirdGap P (savedGap P v b)=Z.of_nat b-overhead P v.
Proof.
 intros R H. destruct (cost_child P R) as (_ & U & _).
 unfold thirdGap,savedGap in H |- *. cbv zeta in H |- *.
 match goal with |- context [Z.of_N (Z.to_N ?z)] =>
   assert (T:0<=z) by
    (destruct z;cbn [Z.of_N Z.to_N] in H;lia) end.
 rewrite Z2N.id by exact T. unfold overhead,MRof. lia.
Qed.
Lemma bill_lower P x g : RegA P ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 2*p4 (Pnx P)+28*Z.of_nat P+81<=bill P x g/15.
Proof.
 intros R H. pose proof (price_floor P x g R H) as A. rewrite fourS in A.
 pose proof (proj2 (exact_fees P x g)) as B.
 destruct R as (C & _ & D).
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P C D).
 assert (F:final3 P=4) by exact (uEcQ_R P C D).
 unfold bill in B |- *. lia.
Qed.
