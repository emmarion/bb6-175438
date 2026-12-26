From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3w_wipe lin3r_round lin3e52_even.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition behindV y l v := lin3w_wipe.CHr l [] (repeat Tp (S v)) (lin3e52_even.fzV y 0inf).
