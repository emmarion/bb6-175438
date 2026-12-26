From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e212_merge lin3e20_zone lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e213_pair lin3e220_choice lin3e220_merge lin3e123_chk lin3e42_fast lin3e330_five lin3e333_return lin3e334_value lin3e220_branches lin3e333_frozen lin3e335_money lin3e335_child lin3e334_five lin3e334_record.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fast_bill ka i j :=
 scaled (PK ka) (fastR ka i j)+fastE (PK ka)-psiE0f (PK ka).
Lemma fast_bill_eq ka i j : (3<=ka)%nat -> fast_bill ka i j=billM ka i j.
Proof.
 intro K. assert (A:RegA (PK ka)) by exact (regA_PL ka 0 K).
 unfold fast_bill,billM,lin3e212_merge.debit.
 rewrite scaled_eq,fastR_eq,fastE_eq,PEf_eq,psiE0f_eq by assumption.
 replace (PEof (PK ka)) with (2*S (PK ka)+2)%nat by (unfold PEof;lia). reflexivity.
Qed.
Definition fast_after ka j d h f :=
 Z.to_N (fastW ka j d h f-fast_bill ka (h+2) (2+S f)-8).
Lemma gap_subtract w b k : 4=Z.of_nat k ->
 Z.to_N (Z.of_nat w-b-8) = N.of_nat (Z.to_nat (-(b+4-Z.of_nat w))-k).
Proof. lia. Qed.
Theorem after_eq ka j d h f : (3<=ka)%nat ->
 fast_after ka j d h f = fgap ka h f (placed_at ka j d h f).
Proof.
 intro K. unfold fast_after,fgap,residueM,remain,signedM.
 rewrite fastW_eq,fast_bill_eq by assumption.
 apply gap_subtract. replace (sizeM ka) with (2*S (PK ka)+2)%nat
  by (unfold sizeM,PEof;lia). exact (cOv4_eq _ (regA_PL ka 0 K)).
Qed.
Definition fast_after5 := fast_after 5 1729 430 1737 432.
Lemma gap5_eq : fast_after5 = fgap 5 h5 f5 placed5.
Proof.
 unfold fast_after5. rewrite after_eq by lia.
 unfold placed5,emitted,h5,f5. reflexivity.
Qed.
Lemma frozen_number : gapb fast_after5 3 125588 125589=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
