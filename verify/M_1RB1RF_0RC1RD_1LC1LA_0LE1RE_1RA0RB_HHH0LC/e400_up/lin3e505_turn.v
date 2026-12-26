From L3 Require lin3e223_place lin3e257_budget lin3e38_fin lin3e502_date lin3e503_direct lin3e503_land lin3e505_pay.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e503_land lin3e503_direct lin3e223_place lin3e38_fin lin3e257_budget.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_pay lin3e502_date.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Definition legacy ka Q (v:fields) :=
 let '(m,G,a,b):=v in
 (forall j, j<=m -> Q<first_date ka+j ->
   full_land (upperP ka) (Z.to_N (exitPay ka Q j))) /\
 match a with
 | None=>True
 | Some _=> Q<first_date ka+m -> merge_test (upperP ka) (D02K ka) (exitPay ka Q m)
 end.
