From BusyCoq Require TM.
From L3 Require lin3e406_entry_run.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
From L3 Require Import lin3e358_buffer lin3e358_entry lin3e395_entry lin3e406_one.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem entry_one :
 exists gd, c0 -[tm]->+ six_entry gd /\ room_after 2 gd (3*reserve6) /\
 Z.of_nat gd<=ceiling6 /\ Z.of_nat gd mod 4=1.
Proof. pose proof lin3e406_entry_run.tagged_entry as A. rewrite offset_one in A. exact A. Qed.
