From Coq Require Import List Arith ZArith NArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e96_ind lin3e366_join lin3e371_drain lin3e373_return lin3e472_return.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition right_at (bare:bool) q :=
 if bare then frozen_tail q else farS (FarO q).
Definition reserve_at (bare:bool) q := q - (if bare then 17 else 16).
Definition jump_at ka := jumpSize ka (throughD ka (depthD ka)).
