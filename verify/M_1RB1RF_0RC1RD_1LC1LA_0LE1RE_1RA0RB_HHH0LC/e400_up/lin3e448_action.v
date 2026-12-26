From L3 Require lin3e137_cnt lin3e221_blocks lin3e221_loop lin3e368_origin lin3e36_resK lin3e374_dates.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e36_resK lin3e368_origin lin3e374_dates lin3e137_cnt lin3e221_blocks.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition first_budget n irr A Q :=
 let ka:=level n in
 2*pairsB irr A (Q+1)<=cntA (S n) irr /\
 fitsK ka (pairBase ka irr (pairsB irr A Q)+10) /\
 enables ka (indexB irr A (Q+2)) (waitB irr A (Q+2)).
Local Opaque lin3e227_relay.balanceAt.
