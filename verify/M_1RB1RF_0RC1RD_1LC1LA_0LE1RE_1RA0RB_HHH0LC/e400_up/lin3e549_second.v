From L3 Require lin3e223_place lin3e257_measured lin3e258_forecast lin3e259_index lin3e27_geo lin3e302_pure lin3e39_inst lin3e504_hist lin3e534_land lin3e547_product lin3e549_bounds lin3e549_fee lin3e549_field lin3e549_gate.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e258_forecast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_fee lin3e302_pure lin3e549_field lin3e549_gate lin3e257_measured lin3e259_index lin3e504_hist lin3e534_land lin3e223_place lin3e549_bounds lin3e547_product.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rootSend ka u G :=
 forecast (lowD ka 3) (due ka (4*S (S u))) (markerAt 2 (4*S (S u)),G,None,None).
Definition normalGap ka u := fromRow (lowD ka 3) (core0 ka u)-2.
Definition basePrice ka :=
 factor (upperP ka) lam2*(muL lam2*(lam2^2*startMass ka)).
Definition secondMass ka u G :=
 lam3^Z.of_nat u*basePrice ka+(lam3-1)*(Z.of_N G-normalGap ka u).
Local Opaque factor lin3e38_k2.kap2K due fromRow lam3.
Lemma root_forecast ka u G :
 (6<=ka)%nat -> rootSend ka u G=nextCall (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G.
Proof.
 intro K. unfold rootSend,nextCall,cycleInput. cbn [fst snd].
 rewrite (proj1 (markers_four (S (S u)))),<-(starting_at _ _ K).
 replace (4*S (S u))%nat with (S (S (S (S (S (4*u+3)))))) by lia.
 replace (2*S (S u))%nat with (S (S (S (2*u+1)))) by lia. reflexivity.
Qed.
Lemma mass_powers l u :
 muL l^Z.of_nat (2*u+1)*l^Z.of_nat (4*u+3-(2*u+1))=
 lamNext l^Z.of_nat u*(muL l*l^2).
Proof.
 replace (4*u+3-(2*u+1))%nat with (2*u+2)%nat by lia.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul.
 change (Z.of_nat 1) with 1. change (Z.of_nat 2) with 2.
 rewrite !Z.pow_add_r by lia. unfold lamNext.
 rewrite <-Z.pow_mul_r,Z.pow_mul_l by lia. rewrite Z.pow_1_r. ring.
Qed.
Lemma root_mass ka u G :
 callMass (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G=secondMass ka u G.
Proof.
 change (factor (upperP ka) lam2*
   (muL lam2^Z.of_nat (2*u+1)*(lam2^Z.of_nat (4*u+3-(2*u+1))*startMass ka))+
   (lam3-1)*(Z.of_N G-(fromRow (lowD ka 3) (core0 ka u)-2))=secondMass ka u G).
 unfold secondMass,basePrice,normalGap.
 rewrite (Z.mul_assoc (_^_) (_^_) (startMass ka)),mass_powers.
 change (lamNext lam2) with lam3. ring.
Qed.
