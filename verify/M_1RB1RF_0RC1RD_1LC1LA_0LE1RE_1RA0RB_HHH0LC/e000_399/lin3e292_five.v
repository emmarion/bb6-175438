From L3 Require lin3e20_zone lin3e245_fire lin3e246_five lin3e251_deposit lin3e251_size lin3e292_room.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e292_room lin3e251_deposit.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e246_five lin3e251_size lin3e245_fire.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma sizes_five : separation (S (Pnx (front4 5))) scale256.
Proof.
 pose proof size256. pose proof child_size5. unfold fourthSize in H0.
 unfold front4. unfold Pnx at 1. unfold separation. lia.
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e221_start.count5 scale256 front4.
