From L3 Require lin3e105_skel lin3e223_place lin3e35_kap lin3e93_sweep lin3v07_zero.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps.
From L3 Require Import lin3e223_place lin3e93_sweep lin3v07_zero.
Local Open Scope nat_scope.
Definition shortPriceO k (g:N) (rest:nat) :=
 let p:=2*PK k+2 in
 lin3e105_skel.rN g=0 /\ (Z.of_N g<=64*p4 (upperP k))%Z /\
 (bnE p<=N.of_nat rest)%N /\
 (p4 (upperP k)<=Z.of_N (N.of_nat rest-bnE p)<=64*p4 (upperP k))%Z.
