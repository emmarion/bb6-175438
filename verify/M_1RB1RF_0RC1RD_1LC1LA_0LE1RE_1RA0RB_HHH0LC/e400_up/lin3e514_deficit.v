From L3 Require lin3e209_supply lin3e20_zone lin3e223_place lin3e224_cross lin3e230_fire lin3e233_train lin3e359_end lin3e35_kap lin3e366_join lin3e366_train lin3e371_drain lin3e371_end lin3e373_return lin3e476_step.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e366_join lin3e371_drain lin3e476_step.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e230_fire lin3e371_end lin3e224_cross.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
From L3 Require Import lin3e373_return.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e233_train lin3e366_train.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e209_supply.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque upperP lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e373_return.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap.
From L3 Require Import lin3e359_end lin3e35_kap.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition upstairs ka := Pnx (upperP ka).
Lemma exponent_distance ka :
 PEof (upstairs ka)=(jump_at ka+(3*P0K ka+5))%nat.
Proof.
 unfold upstairs,jump_at,jumpSize,throughD,endHeight,depthD,sizeD,z3.
 rewrite upperSize. unfold spanD,next_size,end_size,tsize,qHigh,third,PEof,upperP,Pnx,PK. lia.
Qed.
