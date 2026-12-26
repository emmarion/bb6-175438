From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e224_class lin3e38_k2 lin3e38_fin lin3e27_geo lin3e92_inv lin3e259_block lin3e308_narrow lin3e308_gate lin3e259_index lin3e302_test lin3e309_factors lin3e309_compare lin3e257_exit lin3e309_limit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition root_fits ka A Q :=
 exitR lam2 (kap2K ka) (currentR ka A Q) (markerAt A Q)<=M2K ka.
Lemma ratio_positive ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 0<base_power ka /\ 0<root_power ka /\ 0<=root_value ka A Q.
Proof.
 intros K E. assert (X:0<base_power ka) by
  (unfold base_power,pK;apply Z.pow_pos_nonneg;lia).
 assert (P:0<root_power ka) by (unfold root_power;apply Z.pow_pos_nonneg;lia).
 split;[exact X|]. split;[exact P|].
 assert (T:0<meter ka A Q).
 { unfold meter,amount. apply lin3e92_inv.Yq_pos; try lia.
   unfold expOK,largeExp in *. lia. }
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ X)). rewrite Z.mul_0_l.
 eapply Z.le_trans;[|exact (proj1 (root_ratio _ _ _ K E))].
 apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia.
Qed.
Lemma power_positive n :
 0<lam2^Z.of_nat n /\ 0<muL lam2^Z.of_nat n.
Proof. split;apply Z.pow_pos_nonneg;unfold muL,lam2;lia. Qed.
Local Opaque kap2K currentR M2K vL base_power root_power meter.
Theorem light_root ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 (markerAt A Q<=104)%nat -> 2^300*meter ka A Q<=base_power ka ->
 root_fits ka A Q.
Proof.
 intros K E N L. destruct (ratio_positive _ _ _ K E) as (P & X & V).
 unfold root_fits. apply (exact_fit lam2 (kap2K ka) (M2K ka) (currentR ka A Q) (markerAt A Q) ltac:(unfold lam2;lia)).
 exact (safe_ratio _ _ _ _ _ _ _ P X (proj1 (power_positive (markerAt A Q))) (proj2 (power_positive (markerAt A Q))) (root_room _ K) V
  (proj2 (root_ratio _ _ _ K E)) L (small_mark (Z.of_nat (markerAt A Q)) ltac:(clear -N;lia))).
Qed.
Theorem heavy_root ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) -> 0<=currentR ka A Q ->
 (104<=markerAt A Q)%nat -> base_power ka<=2^270*meter ka A Q ->
 ~root_fits ka A Q.
Proof.
 intros K E R N L. destruct (ratio_positive _ _ _ K E) as (P & X & V).
 unfold root_fits. rewrite exact_fit by (unfold lam2;lia). apply Z.le_ngt.
 exact (unsafe_ratio _ _ _ _ _ _ _ P X (proj1 (power_positive (markerAt A Q))) (proj2 (power_positive (markerAt A Q))) (root_cap _ _ _ R) V
  (proj1 (root_ratio _ _ _ K E)) L (large_mark (Z.of_nat (markerAt A Q)) ltac:(clear -N;lia))).
Qed.
