From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3m2_ahalf lin3e20_zone lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e38_l1c lin3e213_pair lin3e220_choice lin3e220_merge lin3e220_branches lin3e212_merge lin3e35_cst lin3e38_sz lin3e221_place.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
