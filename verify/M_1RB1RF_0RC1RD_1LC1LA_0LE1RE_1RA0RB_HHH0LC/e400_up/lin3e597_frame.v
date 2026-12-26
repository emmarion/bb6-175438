From BusyCoq Require TM.
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e532_entry lin3e573_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fullEntry n I src :=
 3<=n /\ c0 -[tm]->+ src /\ entryAt n I src /\ nextHeight (level n)+3<=I.
