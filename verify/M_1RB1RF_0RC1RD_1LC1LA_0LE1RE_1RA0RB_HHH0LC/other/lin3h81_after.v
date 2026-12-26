From L3 Require lin3b2_rle lin3h07_young lin3h67_far.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Definition farT (FbN:N) (T:list run) : lin3h67_far.farPred := fun Q z c=>lin3h07_young.freeAtT 5 FbN T Q z c.
