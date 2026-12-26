From L3 Require lin3e0_fastphi.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e356_width lin3e115_entry lin3e78_old lin3e89_climb lin3e92_inv lin3e362_place lin3e364_credit lin3e364_width lin3e220_merge lin3e335_after lin3e473_res lin3e472_room.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma width7 : Z.of_nat (pair_width 7 4) mod 16777216=11088684.
Proof.
 unfold pair_width. rewrite Nat2Z.inj_add.
 rewrite (packet_width 7 4 24 ltac:(lia) ltac:(vm_compute;lia) (ltac:(apply oldB_P;vm_compute;reflexivity))),
 (packet_width 7 5 24 ltac:(lia) (le_n 5) (ltac:(apply oldB_P;vm_compute;reflexivity))).
 vm_compute. reflexivity.
Qed.
Lemma fixed7 : fixed 7 4 1 mod 16777216=4008633.
Proof. vm_compute. reflexivity. Qed.
Lemma price7 : price10 7 1 mod 16777216=15938372.
Proof.
 unfold price10,remT. rewrite (KR_val 7 ltac:(lia)),<-lin3e0_fastphi.LpF_eq.
 vm_compute. reflexivity.
Qed.
Lemma bill7 : billM 7 (i8K 7 1) 3 mod 16777216=2625784.
Proof. rewrite <-fast_bill_eq by lia. vm_compute. reflexivity. Qed.
Lemma size7 : Z.of_nat (PK 7)=251216.
Proof. unfold PK. pose proof seven_level. lia. Qed.
Lemma prediction7 : predictor 7 1=5679805.
Proof. unfold predictor. rewrite bill7,price7,fixed7,width7,size7. reflexivity. Qed.
