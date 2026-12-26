From L3 Require lin3e27_geo lin3e39_inst lin3e40_l3 lin3e511_scale lin3e522_range lin3e550_gain lin3e554_guard lin3e554_origin lin3e554_source lin3e555_age.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e550_gain.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e40_l3.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_source lin3e554_guard lin3e511_scale lin3e522_range lin3e554_origin.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope Z_scope.
Definition gainAt l u j := muL l^Z.of_nat j*l^Z.of_nat (u-j).
Lemma gain_order l u j v k :
 2<=l -> (j<=u)%nat -> (k<=v)%nat -> (u<=v)%nat -> (j<=k)%nat ->
 gainAt l u j<=gainAt l v k.
Proof.
 intros L J B U I. unfold gainAt. transitivity (muL l^Z.of_nat j*l^Z.of_nat (v-j)).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
   apply Z.pow_le_mono_r;lia.
 - replace (v-j)%nat with ((k-j)+(v-k))%nat by lia.
   replace (Z.of_nat k) with (Z.of_nat j+Z.of_nat (k-j)) by lia.
   rewrite Nat2Z.inj_add,!Z.pow_add_r by lia. rewrite Z.mul_assoc.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
   apply Z.pow_le_mono_l. unfold muL. lia.
Qed.
Lemma base_band ka :
 (60<=ka)%nat -> lo3K ka<=initialUpper ka /\ 0<=vL lam3 (kap3K ka) (initialUpper ka).
Proof.
 intro K. rewrite first_upper by exact K.
 destruct (age_range ka 2 0 ltac:(lia) K ltac:(lia) ltac:(unfold spanT;lia)) as ([A _] & B).
 exact (conj A B).
Qed.
Lemma measured_value ka u j :
 (j<=u)%nat -> vL lam3 (kap3K ka) (upperValue ka u j)=
 gainAt lam3 u j*vL lam3 (kap3K ka) (initialUpper ka).
Proof. intro J. rewrite age_at,age_mass by exact J. unfold gainAt. ring. Qed.
Theorem upper_order ka u j v k :
 (60<=ka)%nat -> (j<=u)%nat -> (k<=v)%nat -> (u<=v)%nat -> (j<=k)%nat ->
 upperValue ka u j<=upperValue ka v k.
Proof.
 intros K J B U I. pose proof (proj1 high_scale) as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj2 (base_band ka K))
    (gain_order lam3 u j v k L J B U I)) as E.
 rewrite <-!measured_value in E by assumption. unfold vL in E.
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (lam3-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Theorem within_row ka u v j :
 (60<=ka)%nat -> (j<=v<=u)%nat -> (j<=u/2)%nat ->
 upperValue ka u (u/2)<=M3K ka -> upperBand ka (upperValue ka v j).
Proof.
 intros K B I H. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - pose proof (upper_order ka 0 0 v j K (le_n _) ltac:(lia) ltac:(lia) ltac:(lia)) as A.
   rewrite age_at in A by lia. exact (Z.le_trans _ _ _ (proj1 (base_band ka K)) A).
 - exact (Z.le_trans _ _ _ (upper_order ka v j u (u/2) K ltac:(lia) ltac:(lia) ltac:(lia) I) H).
Qed.
