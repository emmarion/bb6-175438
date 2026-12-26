From Coq Require Import Arith NArith ZArith Znumtheory Lia List.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e92_inv lin3e227_relay lin3e374_dates lin3e502_date.
Import ListNotations.
From L3 Require Import lin3e504_age lin3e259_trail lin3e257_measured lin3e504_hist lin3e498_band lin3e223_place.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
Lemma due_band ka Q :
 (6<=ka)%nat -> (40+8*Q<=12*ka)%nat -> highBand ka (due ka Q).
Proof.
 intros K H. unfold due,remB,balanceAt. apply early_band;[exact K| |].
 - destruct (dated_indices Q) as (E & F). unfold expOK. lia.
 - rewrite (proj1 (dated_indices Q)). lia.
Qed.
Local Opaque balanceAt.
Lemma two_rates j :
 1<=muL lam2^Z.of_nat j<=lam2^Z.of_nat (j+j).
Proof.
 split.
 - pose proof (Z.pow_pos_nonneg (muL lam2) (Z.of_nat j) ltac:(unfold muL,lam2;lia) ltac:(lia)). lia.
 - replace (Z.of_nat (j+j)) with (2*Z.of_nat j) by lia.
   rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l;unfold muL,lam2;lia.
Qed.
Lemma band_max ka r : highBand ka r -> r<=M2K ka.
Proof.
 intros (_ & [_ H] & _). unfold M2K. apply Z.div_le_lower_bound;[lia|].
 unfold D02K,upperP in H. lia.
Qed.
Lemma aged_band ka Q j :
 (6<=ka)%nat -> (40+8*((j+j)+Q)<=12*ka)%nat ->
 highBand ka (aged ka j (due ka Q)).
Proof.
 intros K H. destruct (due_band ka Q K ltac:(lia)) as (L & [D _] & V).
 destruct (due_band ka (j+j+Q) K H) as (_ & [_ U] & _).
 assert (A:vL lam2 (kap2K ka) (due ka Q)<=vL lam2 (kap2K ka) (aged ka j (due ka Q))<=
   vL lam2 (kap2K ka) (due ka (j+j+Q))).
 { rewrite aged_mass,due_mass by exact K. destruct (two_rates j) as (P & R).
   split;[rewrite <-Z.mul_1_l at 1|];apply Z.mul_le_mono_nonneg_r;assumption. }
 unfold highBand. unfold vL,lam2 in *. lia.
Qed.
Theorem written_band ka Q j :
 (6<=ka)%nat -> (40+16*Q<=12*ka)%nat -> (j<Q)%nat ->
 highBand ka (trailAt (lowD ka 3) (due ka Q) j).
Proof.
 intros K H J. rewrite written_value by assumption. unfold old. apply aged_band;lia.
Qed.
