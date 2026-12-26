From L3 Require lin3e103_asc lin3e227_upper lin3e257_div lin3e30_carry lin3e525_tick lin3e672_lean.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e103_asc lin3e257_div.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e30_carry.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e525_tick lin3e672_lean.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque token lin3e230_cost.thirdGap lin3e223_place.bigToken.
From L3 Require Import lin3e30_carry lin3e227_upper.
Local Open Scope nat_scope.
Definition backGap P x g := (Z.to_N (token P x g)-2)%N.
Definition placed Q a :=
 [([sixGap Q],Some (Z.to_N (a-tollL Q)),@None N)].
Lemma place_new Q a R :
 1<=Q -> (0<=tollL Q<=a)%Z -> walks Q a [] R (placed Q a) R.
Proof.
 intros K [L U] X G. apply ascV_W. apply ascV_nil;[exact K|fold (tollL Q);lia|lia].
Qed.
