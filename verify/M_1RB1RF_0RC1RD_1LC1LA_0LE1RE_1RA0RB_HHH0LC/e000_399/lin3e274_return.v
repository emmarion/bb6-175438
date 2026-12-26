From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e34_tr lin3e227_room lin3e229_hit lin3e232_psi lin3e237_value lin3e39_sz lin3e42_fast lin3e257_div lin3e16_child lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma price_floor P x g : RegA P ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 15*p4 (S (Pnx P))<=2*price3 P x g.
Proof.
 intros ((J & _) & _) L. unfold hitValue in L.
 exact (psi_lower P _ ltac:(lia) ltac:(rewrite p4_eq;exact L)).
Qed.
Lemma yield_floor P x g : RegA P -> 0<=x ->
 price3 P x g<=yield3 P x g.
Proof.
 intros (R & _ & R') H. unfold yield3.
 pose proof (OGPE_R P R) as T.
 assert (U:0<FF (pc3 P)) by (unfold FF;apply Z.pow_pos_nonneg;lia).
 set (s:=128*4^Z.of_nat P) in *.
 rewrite Z.mul_add_distr_r,Z.mul_1_l. lia.
Qed.
Lemma next_scale P :
 4096*(p4 P*p4 P)<=p4 (S (Pnx P)).
Proof.
 assert (L:(P+P+6<=S (Pnx P))%nat) by (unfold Pnx;lia).
 pose proof (compare_p4 _ _ L) as V. rewrite !p4plus in V.
 change (p4 6) with 4096 in V. lia.
Qed.
Theorem return_reserve P M x g :
 RegA P -> 4*M<=4^Z.of_nat P -> 0<=x ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 2<=token P x g /\ B0of P M<=token P x g-2.
Proof.
 intros R B H U.
 pose proof (price_floor _ _ _ R U) as T.
 pose proof (yield_floor P x g R H) as V.
 pose proof (proj1 (exact_fees P x g)) as W.
 pose proof (next_scale P) as S0. pose proof (four_pos (S (Pnx P))) as D.
 assert (A:2<=token P x g) by lia. split;[exact A|].
 rewrite <- (Z2N.id (token P x g-2) ltac:(lia)).
 apply large_B0;[exact R|exact B|]. rewrite Z2N.id by lia. lia.
Qed.
