From L3 Require lin3e223_place lin3e257_exit lin3e27_geo lin3e302_pure lin3e302_rise lin3e304_many lin3e39_inst lin3e547_product lin3e549_gate lin3e549_second.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_exit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e302_pure lin3e549_gate lin3e223_place lin3e304_many lin3e547_product lin3e549_second lin3e302_rise.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition regularPrice ka u := lam3^Z.of_nat u*basePrice ka.
Definition accepts ka u := priceTest lam3 (threshold ka 1) (regularPrice ka u) (u/2).
Local Opaque lam3 lin3e38_k2.kap2K startMass factor normalGap.
Lemma shifted_power l u :
 lamNext l*l^Z.of_nat (2*S (S u))*(lamNext l^Z.of_nat u*(muL l*l^2))=
 muL l^Z.of_nat (2*S (S u)-1)*l^Z.of_nat (4*S (S u)).
Proof.
 rewrite <-mass_powers.
 replace (2*S (S u)-1)%nat with ((2*u+1)+2)%nat by lia.
 replace (4*S (S u))%nat with ((2+(2*S (S u)))+(4*u+3-(2*u+1)))%nat by lia.
 rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2. unfold lamNext. ring.
Qed.
Lemma regular_transfer ka u :
 upward (upperP ka) lam2 (2*S (S u)) (lam2^Z.of_nat (4*S (S u))*startMass ka)=regularPrice ka u.
Proof.
 unfold upward,regularPrice,basePrice.
 change lam3 with (lamNext lam2).
 apply exact_quotient.
 - pose proof (lamNext_ge lam2 ltac:(unfold lam2;lia)).
   pose proof (Z.pow_pos_nonneg lam2 (Z.of_nat (2*S (S u))) ltac:(unfold lam2;lia) ltac:(lia)). nia.
 - pose proof (shifted_power lam2 u) as H.
   replace (factor (upperP ka) lam2*muL lam2^Z.of_nat (2*S (S u)-1)*
        (lam2^Z.of_nat (4*S (S u))*startMass ka)) with
     (factor (upperP ka) lam2*(muL lam2^Z.of_nat (2*S (S u)-1)*lam2^Z.of_nat (4*S (S u)))*startMass ka)
     by ring.
   rewrite <-H. ring.
Qed.
