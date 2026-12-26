From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3e50_sweep lin3e58_eb.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lifeNeed (st1 : rst) : N :=
  let '(Fm, rho, n) := st1 in match Fm with FE q t1 => usedFN Fm rho rho + cOvN q | _ => 0 end.
