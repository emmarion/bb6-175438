From L3 Require lin3e39_inst lin3e546_gate lin3e547_bounds lin3e547_product lin3e547_unit lin3e549_bounds lin3e549_normal lin3e550_gain lin3e550_rate lin3e550_scale.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e546_gate lin3e549_bounds lin3e547_product lin3e549_normal lin3e547_bounds lin3e547_unit lin3e550_scale lin3e550_rate lin3e550_gain.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma compare_scales X A D N V :
 0<X -> 0<A -> 0<=N -> 0<V -> 2^9*V<=N ->
 2^125*X^3*A<=D -> N*D<2^165*X^4 ->
 V*A<=2^31*X.
Proof.
 intros P U E J L B H.
 assert (M:2^9*V*(2^125*X^3*A)<2^165*X^4).
 { eapply Z.le_lt_trans;[|exact H]. apply Z.mul_le_mono_nonneg;
    [lia|exact L|apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia]|exact B]. }
 apply (proj2 (Z.mul_le_mono_pos_l _ _ _ (Z.mul_pos_pos (2^134) (X^3)
    ltac:(lia) (Z.pow_pos_nonneg X 3 P ltac:(lia))))).
 replace (2^134*X^3*(V*A)) with (2^9*V*(2^125*X^3*A)) by ring.
 replace (2^134*X^3*(2^31*X)) with (2^165*X^4) by ring. lia.
Qed.
Local Opaque lam3.
Lemma lead_bound u t : 9+148*Z.of_nat t<=extraBits u ->
 2^9*lam3^Z.of_nat t<=2^extraBits u.
Proof.
 intro H. eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_l;[lia|apply (Z.pow_le_mono_l lam3 (2^148));pose proof high_scale;lia].
 - rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Local Opaque startMass lin3e309_factors.root_power initialRise regularPrice increase.
Theorem root_lead ka u t :
 (6<=ka)%nat -> accepts ka u -> 9+148*Z.of_nat t<=extraBits u ->
 rootLimit ka (callDate (u+t)).
Proof.
 intros K H N. apply full_limit.
 assert (V:0<lam3) by (pose proof high_scale;lia).
 assert (P:0<increase (callDate u)).
 { pose proof (lower_speed (callDate u)) as B.
   pose proof (Z.pow_pos_nonneg 2 (slow (callDate u)) ltac:(lia) ltac:(unfold slow;lia)). lia. }
 assert (E:increase (callDate (u+t))=lam3^Z.of_nat t*increase (callDate u)).
 { rewrite !at_call,Nat2Z.inj_add,Z.pow_add_r by lia. ring. }
 rewrite E,<-Z.mul_assoc.
 eapply Z.le_trans;[|exact (proj1 (ceiling_bounds ka K))].
 destruct (initial_ratio ka K) as (X & _ & S0 & _).
 exact (compare_scales _ _ (regularPrice ka u) (2^extraBits u) (lam3^Z.of_nat t) X (Z.mul_pos_pos _ _ P S0)
    (Z.pow_nonneg 2 (extraBits u) ltac:(lia)) (Z.pow_pos_nonneg lam3 (Z.of_nat t) V ltac:(lia))
    (lead_bound u t N) (price_floor_at ka u K)
    (Z.lt_le_trans _ _ _ (extra_cost ka u K H) (second_ceiling ka K))).
Qed.
