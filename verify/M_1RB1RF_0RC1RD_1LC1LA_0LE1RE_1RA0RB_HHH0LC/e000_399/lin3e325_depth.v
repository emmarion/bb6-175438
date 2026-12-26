From L3 Require lin3e221_loop lin3e259_block lin3e323_relay lin3e325_branch lin3e36_resK.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e323_relay lin3e221_loop lin3e36_resK lin3e325_branch.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition PartialReady n N v A (b:nat->nat) q :=
 let ka:=level n in
 0<b (q+1)<=b q /\
 2*pairsAt A (q+1)<=N /\ fitsK ka (basePair ka (pairsAt A q)+10) /\
 split_test ka (indexAt A (q+2)) (waitingAt A (q+2)) /\
 front_cost ka v A q (b (q+1)).
Local Opaque lin3e323_base.RootInv.
