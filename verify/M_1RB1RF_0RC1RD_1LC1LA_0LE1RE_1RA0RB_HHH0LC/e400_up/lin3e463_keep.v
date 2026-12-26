From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e11_inv lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e221_loop lin3e257_measured lin3e369_relay lin3e374_dates lin3e337_keep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition Store n irr l v A Q (b:nat->nat) (T:nat->list run->Prop) c :=
 let ka:=level n in let d:=lowD ka v in let r:=remB ka irr A Q in
 exists xs Rt, length xs=b Q /\ valid_writes d xs /\ Firstd d r xs /\
 T Q (leftover d (b (Q+1)) xs Rt) /\
 RelayAt n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l
    (den (trailRuns (gapsOf (dP d) xs) Rt) 0inf) c.
