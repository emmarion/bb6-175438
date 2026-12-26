From Coq Require Import List Arith Lia NArith ZArith.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e224_cross lin3e230_fire lin3e236_deposit lin3e238_cross lin3e217_five lin3e218_return lin3e221_loop lin3e225_path lin3e226_space lin3e226_train lin3e233_pass lin3e233_train lin3e234_scale.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition odd4 n := 2+(depositSize n+even4 (level n)).
Lemma odd_later n : even3 n<=odd4 n.
Proof. unfold odd4. rewrite (proj2 (proj2 (deposit_scale n))). lia. Qed.
Lemma size961 :
 (N.of_nat (even3 1)=459188 /\ N.of_nat (even4 5)=502356 /\ N.of_nat (odd4 1)=961545)%N.
Proof.
 assert (D:depth 1=82417) by exact both_size.
 assert (B:(N.of_nat (depth 1)=82417)%N) by (rewrite D;vm_compute;reflexivity).
 clear D.
 assert (K:(N.of_nat (P0K 5)=7847)%N) by (rewrite P0K_5;vm_compute;reflexivity).
 unfold odd4,even3,even4,depositSize,z3,third,span3,exitSize,trainExit,childP,qHigh,front3,upperP,Pnx,PK.
 change (level 1) with 5. lia.
Qed.
