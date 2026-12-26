From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e302_rise lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e304_many lin3e305_room lin3e305_transfer lin3e302_test lin3e311_up lin3e311_kappa.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque row_scale threshold lamT muL.
Theorem upward_large ka i n V a b E F :
 (0<n)%nat -> 0<=V -> 0<=a -> 0<=b -> 0<=E -> 0<=F ->
 2^a*lamT i^Z.of_nat (n-1)<=muL (lamT i)^Z.of_nat (n-1) ->
 2^b<=lamT i^3 -> E<=F+(4+a+b) -> row_scale ka i<=2^E*V ->
 row_scale ka (S i)<=2^F*upward (PL ka (S i)) (lamT i) n V.
Proof.
 intros N U A B I J R T D H.
 pose proof (growth_floor ka i n V a b N U A B R T) as G.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (scale_pos ka i))).
 rewrite <- Z.mul_assoc. eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact G]].
 rewrite !Z.mul_assoc,<-Z.pow_add_r by lia.
 rewrite (Z.mul_comm (row_scale ka (S i))).
 apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos ka (S i));lia|].
 eapply Z.le_trans;[exact H|]. apply Z.mul_le_mono_nonneg_r;[assumption|apply Z.pow_le_mono_r;lia].
Qed.
Theorem price_large ka i n j V a b E :
 0<=V -> 0<=a -> 0<=b -> 0<=E ->
 2^a*lamT i^Z.of_nat n<=muL (lamT i)^Z.of_nat n ->
 2^b<=lamT i^Z.of_nat j -> 1+E<=a+b ->
 kapT ka i<=row_scale ka i -> row_scale ka i<=2^E*V ->
 ~fits_weight (lamT i) (threshold ka i) V n j.
Proof.
 intros U A B I R T D K H. pose proof (threshold_bound _ _ K) as C.
 assert (Y:threshold ka i<=2^a*2^b*V).
 { eapply Z.le_trans;[exact C|]. eapply Z.le_trans with (2*(2^E*V));[lia|].
   rewrite Z.mul_assoc, <- Z.pow_add_r by lia. change 2 with (2^1) at 1.
   rewrite <- Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_r;[exact U|apply Z.pow_le_mono_r;lia]. }
 unfold fits_weight. apply Z.le_ngt. pose proof (lamT_ge i) as L.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact Y]|].
 rewrite Z.mul_assoc.
 replace (lamT i^Z.of_nat n*(2^a*2^b)*V)
    with (2^a*lamT i^Z.of_nat n*2^b*V) by ring.
 rewrite (Z.mul_assoc (_^_) (_^_) V).
 apply Z.mul_le_mono_nonneg_r;[exact U|]. apply Z.mul_le_mono_nonneg.
 - apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
 - exact R.
 - apply Z.pow_nonneg;lia.
 - exact T.
Qed.
