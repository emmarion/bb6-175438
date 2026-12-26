From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e35_kap lin3e20_zone lin3e92_inv lin3e9_inv lin3e38_l1c lin3e35_hcr lin3e38_sz lin3e223_place lin3e223_cycle lin3e38_k2 lin3e224_balance.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo lin3e38_fin lin3e12_unit2 lin3e224_class lin3e224_bounds lin3e224_margin lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma compact_con ka : (3<=ka)%nat ->
 4+CONK ka=18*Z.of_nat (PK ka)+17-64*4^Z.of_nat (PK ka).
Proof.
 intro K. pose proof (CON_K ka K) as C.
 assert (D:4^Z.of_nat (S (2*PK ka+4))=4*4^Z.of_nat (S (2*PK ka+3))).
 { replace (2*PK ka+4)%nat with (S (2*PK ka+3)) by lia. rewrite <- !p4_eq. apply fourS. }
 rewrite D in C. rewrite <- (p4_eq (S (PK ka))), fourS, p4_eq in C. lia.
Qed.
Lemma raised_power ka :
 4^Z.of_nat (upperP ka)=65536*(4^Z.of_nat (PK ka))^4.
Proof.
 unfold upperP,Pnx. replace (Z.of_nat (4*PK ka+8)) with (8+Z.of_nat (PK ka)*4) by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
Definition upperOK ka r :=
 r mod mZ (ka+5)=c2K ka /\ lo2K ka<=r /\
 0<=D02K ka+4*r<=4^Z.of_nat (upperP ka) /\ 0<=vL lam2 (kap2K ka) r.
Theorem upper_guard ka i t :
 (3<=ka)%nat -> gates ka i t -> margin ka i t -> largeExp ka i t ->
 upperOK ka (balanced ka (remT ka i (2+t))).
Proof.
 intros K H M E. split;[exact (upper_class ka i t K E)|].
 destruct (tiny_input ka i t K H M) as (V & Y).
 destruct H as (((_ & A) & G & _) & _).
 destruct (remT_range ka K i (2+t) ltac:(lia) ltac:(unfold valOKh,expOK in *;lia) A) as (X & _).
 pose proof (hcr0_K ka K) as C.
 pose proof (regP ka K) as R. pose proof (A_big _ R) as L.
 pose proof (n_A _ R) as D.
 pose proof (slope_bound _ L) as S0'. rewrite <- (FF_A ka K) in S0'.
 fold (upperSlope ka) in S0'.
 pose proof (balance_bound _ (Z.of_nat (PK ka)) (remT ka i (2+t)) (crK ka) (upperSlope ka) L ltac:(lia) ltac:(lia)
    ltac:(lia) C V Y S0') as B.
 assert (P:0<=vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))).
 { rewrite factor_balance. apply Z.mul_nonneg_nonneg;[|lia].
   unfold magnify. assert (0<=upperSlope ka) by (clear - L S0';nia). lia. }
 split;[|split;[|exact P]];clear P;
 unfold balanced,upperBalance,upperBase;rewrite step_delta,(compact_con ka K);
 unfold lo2K,D02K,RloN2;try rewrite raised_power;unfold Pnx;clear - B;lia.
Qed.
