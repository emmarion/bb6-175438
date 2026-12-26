From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e123_chk lin3e395_class lin3e342_fold lin3e123_data.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition limit (xs:list itb) (ss:list sgb) :=
 weights xs + 4*Z.of_nat (length ss)+32.
Lemma length_tests :
 forallb (item_check 16411559) (aligned 0)=true /\
 forallb (segment_check 16411559) r5_ss=true /\
 limit (aligned 0) r5_ss<=65536.
Proof. vm_compute. repeat split;discriminate. Qed.
