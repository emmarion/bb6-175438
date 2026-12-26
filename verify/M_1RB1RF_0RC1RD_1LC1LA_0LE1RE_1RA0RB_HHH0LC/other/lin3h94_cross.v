From BusyCoq Require Individual62.
From L3 Require lin3e221_loop lin3e221_place lin3e223_cycle lin3e223_place lin3e223_token lin3e224_rear lin3e227_relay lin3e368_origin lin3e93_sweep lin3e96_ind lin3h05_origin.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_bridge.freeAt upperP.
From L3 Require Import lin3e93_sweep lin3e96_ind lin3h05_origin lin3e223_cycle lin3e368_origin lin3e221_place lin3e221_loop lin3e223_place lin3e223_token lin3e224_rear lin3e227_relay.
Local Opaque upperP.
Local Opaque freeAtO.
Definition crossAt (o:bool) n Fb Q (out:side) dst :=
 let ka:=level n in let k:=pairsO o Q in
 let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 let j:=nextEight b in let d:=twoExtra u in
 gates ka b u /\ exists s m,carryData ka b u s m /\
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 slot n o (S k) (S d) (Placed w) (Lres (S n) Fb) out dst.
