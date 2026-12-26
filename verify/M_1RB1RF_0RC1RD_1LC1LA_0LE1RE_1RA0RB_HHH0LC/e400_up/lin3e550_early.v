From L3 Require lin3e223_place lin3e27_geo lin3e302_rise lin3e305_rate lin3e305_room lin3e305_transfer lin3e309_factors lin3e311_small lin3e547_product lin3e547_unit lin3e549_curve lin3e549_normal lin3e549_second lin3e550_gain lin3e83_law.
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
From L3 Require Import lin3e223_place lin3e547_product lin3e549_second lin3e302_rise lin3e549_normal lin3e83_law lin3e549_curve lin3e547_unit lin3e305_transfer lin3e305_room lin3e309_factors lin3e550_gain lin3e311_small lin3e305_rate.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque startMass root_power.
Lemma seed_scale ka E :
 (6<=ka)%nat -> 0<=E -> E+2*Z.of_nat ka+495<=pK ka ->
 2^E*(lam2^8*startMass ka)<=row_scale ka 0.
Proof.
 intros K P U. destruct (initial_ratio ka K) as (X & V & A & _ & B).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ V)).
 rewrite <-!Z.mul_assoc.
 eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;[unfold lam2;lia|exact B].
 - change (row_scale ka 0) with (lam2*root_power ka).
   replace (lam2*root_power ka*base_power ka) with (lam2*base_power ka*root_power ka) by ring.
   rewrite !Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[lia|].
   eapply Z.le_trans with (base_power ka);[|unfold lam2;lia].
   assert (J:lam2^8<=2^288) by (vm_compute;discriminate).
   eapply Z.le_trans.
   + apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
     apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact J].
   + unfold base_power. rewrite <-!Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Local Opaque lin3e39_inst.lam3 basePrice.
Theorem safe_second ka u :
 (6<=ka)%nat -> 149*Z.of_nat u+2*Z.of_nat ka+636<=pK ka -> accepts ka u.
Proof.
 intros K U.
 assert (W:2^(4+149*Z.of_nat u)*basePrice ka<=row_scale ka 1).
 { pose proof (proj1 (proj2 (proj2 (initial_ratio _ K)))) as B.
   pose proof (transfer_step ka 0 4 (lam2^8*startMass ka)
     (141+149*Z.of_nat u) (4+149*Z.of_nat u)
     ltac:(lia) ltac:(unfold lam2;lia) ltac:(lia) ltac:(change (depth_unit 0) with 1;lia)
     (seed_scale ka (141+149*Z.of_nat u) K ltac:(lia) ltac:(lia))) as A.
   pose proof (regular_transfer ka 0) as D.
   change (upward (upperP ka) lam2 4 (lam2^8*startMass ka)=1*basePrice ka) in D.
   rewrite Z.mul_1_l in D. rewrite <-D. exact A. }
 pose proof (base_positive _ K) as Y.
 refine (price_small ka 1 (u/2) u (basePrice ka) (4+149*Z.of_nat u) 148
   ltac:(lia) ltac:(lia) ltac:(lia) (proj2 high_scale) _ W).
 pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.
