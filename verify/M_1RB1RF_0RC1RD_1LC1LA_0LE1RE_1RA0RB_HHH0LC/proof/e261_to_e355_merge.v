(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e213_to_e221_partial e26_to_e485_digits e27_to_e28_merge e27_to_e38_up
 e30_to_e40_chk m1_to_m2_reent.
From L3 Require lin3e41_tow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e261_birth.
Import lin3e41_tow lin3e34_tr lin3e227_upper.
Definition seedRoom e u :=
 0<=u /\ Z.max 4100 (MRof (dP e) (dM e)+4)<=u-tollL (dP e).
Definition seedRow e u : lst :=
 ([],(6*lin3e0_fastphi.LpF (dP e))%N,Some (Z.to_N (u-tollL (dP e))),None).
Local Opaque MRof tollL seedRow.
End lin3e261_birth.

Module lin3e355_merge.
Import lin3m2_ahalf lin3e20_zone lin3e27_merge lin3e35_kap lin3e38_l1c lin3e213_pair lin3e220_choice lin3e220_merge lin3e220_branches lin3e212_merge
 lin3e35_cst lin3e38_sz lin3e221_place.
Lemma bill_zero ka i j : (3<=ka)%nat -> billM ka i j mod 4=0.
Proof.
 intro K. unfold billM,lin3e212_merge.debit.
 replace (PEof (PK ka)) with (2*S (PK ka)+2)%nat by (unfold PEof;lia).
 rewrite (psiE0_K ka K). unfold PEc,PK. lia.
Qed.
Lemma merge_four ka i j w :
 (3<=ka)%nat -> (0<residueM ka i j w)%nat ->
 Z.of_nat (residueM ka i j w) mod 4=Z.of_nat w mod 4.
Proof.
 intros K P. pose proof (bill_zero ka i j K).
 assert (E:lin3m2_ahalf.cOv (sizeM ka)=4%nat).
 { unfold sizeM,PEof. replace (2*PK ka+4)%nat with (2*S (PK ka)+2)%nat by lia.
   exact (cOvPE_K ka K). }
 unfold residueM,remain,signedM in *. lia.
Qed.
Lemma placed_four ka i t m :
 (3<=ka)%nat -> (0<gapAfter ka i t m)%nat ->
 Z.of_nat (gapAfter ka i t m) mod 4=(Z.of_nat m-1) mod 4.
Proof.
 intros K H. unfold gapAfter,lin3e221_place.expense,fixedCost in *.
 rewrite (KR_R _ (regP ka K)) in H |- *. lia.
Qed.
End lin3e355_merge.
