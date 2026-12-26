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
From L3 Require Import lin3e39_inst lin3e302_pure lin3e534_land lin3e223_place lin3e549_bounds lin3e547_product lin3e549_second lin3e549_normal lin3e547_unit lin3e311_factor lin3e309_factors.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition initialRise := muL lam2^6*lam2^5.
Lemma at_call u :
 increase (callDate u)=initialRise*lam3^Z.of_nat u.
Proof.
 unfold increase,callDate. cbv zeta.
 rewrite (proj2 (proj2 (proj2 (markers_four (S (S u)))))).
 replace (4*S (S u)+3-(2*S (S u)+2))%nat with (5+2*u)%nat by lia.
 replace (2*S (S u)+2)%nat with (6+2*u)%nat by lia.
 change lam3 with ((lam2*muL lam2)^2).
 rewrite <-Z.pow_mul_r,Z.pow_mul_l by lia.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2. change (Z.of_nat 5) with 5. change (Z.of_nat 6) with 6.
 unfold initialRise. ring.
Qed.
Lemma rate_numbers :
 2^125*initialRise<=2^20*lam2^3*lam3^2*(muL lam2*lam2^2).
Proof. vm_compute. discriminate. Qed.
Local Opaque factor lam3 initialRise startMass.
Lemma rate_floor ka : (6<=ka)%nat ->
 2^125*root_power ka^3*initialRise*startMass ka<=basePrice ka.
Proof.
 intro K. destruct (initial_ratio ka K) as (P & _ & T & _).
 pose proof (factor_floor (upperP ka) lam2 ltac:(unfold lam2;lia)) as A.
 change (2^20*root_power ka^3*lam2^3*lam3^2<=factor (upperP ka) lam2) in A.
 unfold basePrice.
 replace (2^125*root_power ka^3*initialRise*startMass ka)
   with (2^125*initialRise*(root_power ka^3*startMass ka)) by ring.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;
    [apply Z.pow_nonneg|];lia|exact rate_numbers]|].
 replace (2^20*lam2^3*lam3^2*(muL lam2*lam2^2)*(root_power ka^3*startMass ka))
  with (2^20*root_power ka^3*lam2^3*lam3^2*(muL lam2*(lam2^2*startMass ka))) by ring.
 apply Z.mul_le_mono_nonneg_r;[unfold muL,lam2;lia|exact A].
Qed.
Theorem price_floor_at ka u :
 (6<=ka)%nat ->
 2^125*root_power ka^3*(increase (callDate u)*startMass ka)<=regularPrice ka u.
Proof.
 intro K. rewrite at_call. unfold regularPrice.
 replace (2^125*root_power ka^3*(initialRise*lam3^Z.of_nat u*startMass ka))
 with (lam3^Z.of_nat u*(2^125*root_power ka^3*initialRise*startMass ka)) by ring.
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;pose proof (lamNext_ge lam2 ltac:(unfold lam2;lia));change (2<=lam3) in H;lia|exact (rate_floor _ K)].
Qed.
