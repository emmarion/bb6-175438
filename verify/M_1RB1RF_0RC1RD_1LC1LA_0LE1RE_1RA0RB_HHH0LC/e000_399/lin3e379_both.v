From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e238_cross lin3e245_fire.
Import ListNotations.
From L3 Require Import lin3e376_size.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma odd_size ka : fourthSize ka=2*even4 ka+1.
Proof. unfold fourthSize,even4,Pnx. lia. Qed.
Theorem contact_sizes :
 Z.of_nat (fourthSize 5)=1004713%Z /\ Z.of_nat (fourthSize 6)=4019369%Z.
Proof. rewrite !odd_size. destruct opening_sizes. lia. Qed.
