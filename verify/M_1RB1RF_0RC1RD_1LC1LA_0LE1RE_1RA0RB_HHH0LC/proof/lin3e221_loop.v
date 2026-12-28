From L3 Require Import c4_to_e30_gen e115_to_e211_gate e121_to_e202_path e210_to_e690_price e21_to_e196_balance.
From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition level n := S (S n)+2.
