From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e197_turn lin3e93_sweep lin3e204_room lin3e38_lvk lin3e205_fall lin3e205_four lin3e48_abse lin3e205_arrival lin3e51_sweepv lin3e208_marker lin3e116_abs lin3e91_irr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma amplification p V : (10<=p)%nat -> p4 p <= V ->
  2000 * p4 (S p) <= 16 * absI V (dtsN p) + 16.
Proof.
 intros H A. rewrite absI_aff,dtsN_length. pose proof (absI_dts p) as D.
 replace (16^Z.of_nat p) with (4^Z.of_nat p * 4^Z.of_nat p) in D
  by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite !p4_eq in *. rewrite p4S.
 assert (B:4^Z.of_nat 10 <= 4^Z.of_nat p) by (apply Z.pow_le_mono_r;lia).
 change (4^Z.of_nat 10) with 1048576 in B.
 revert A D B. generalize (4^Z.of_nat p) (absI 0 (dtsN p)). clear.
 intros z b A D B. pose proof (Z.mul_le_mono_nonneg_l z V z ltac:(lia) A).
 pose proof (Z.mul_le_mono_nonneg_l 1048576 z z ltac:(lia) B). lia.
Qed.
Lemma high_value ka i : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 2000*p4 (S (P0K ka)) <= arriveV ka i.
Proof.
 intros H J. destruct (start4 ka i H J) as (_ & _ & (_ & F) & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (p4_Lp (P0K ka)).
 unfold arriveV. apply amplification; [lia|].
 unfold backI,PbK,left3 in F. rewrite base_scale in F.
 unfold delta. lia.
Qed.
Lemma easy_train p (I:Z) (g:N) :
 (10<=p)%nat -> 1000*p4 (S p) <= I -> I + 11 <= p4 (S (2*p+3)) ->
 32 * Z.of_nat (S p + S (2*p+3)) + 72 <= Z.of_N g ->
 vobj (K1,[0%nat],(2*p+3)%nat,I) (OT (dtsN (S (S p))) g) =
   Some (KV,[0%nat],(3 + (S p + S (2*p+3)))%nat,64 * trv (S p) (I1of (shift0 I) p) + 152 - Z.of_N g).
Proof.
 intros H A B G.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as T.
 rewrite p4_eq in A.
 apply all_train; try lia.
 - rewrite p4S. lia.
 - unfold lval,I1of,shift0. cbn [hv]. rewrite (p4S (S p)).
   destruct (Nat.even (bres I)); lia.
Qed.
