From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e220_choice lin3e221_full lin3e223_place lin3e451_plan lin3e457_named lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_full lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e220_choice lin3e223_place lin3e451_plan lin3e457_named lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition entryGap := joinGap 6 6974 1742.
Definition frontGap := trlG 6 entryGap six_plan.
Definition emitted6 := trlO 6 6974 1742 entryGap [] six_plan.
Definition old6 Rt w R :=
 frozenM 6 6974 1742 w (den R 0inf)=den Rt 0inf /\
 (p4 (upperP 6)<=Z.of_nat (residueM 6 6974 (2+1742) w))%Z.
Local Opaque lin3e91_chain.Fb1R six_plan TrL lin3e451_pairs.residual.
