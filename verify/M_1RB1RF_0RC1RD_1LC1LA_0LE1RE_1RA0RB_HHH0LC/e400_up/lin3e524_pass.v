From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e522_exact.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition allowedG P lo M r rs :=
 Forall (fun x=>lo<=x<=M) rs /\
 Forall (fun x=>lo<=x<=M /\ upper_land P (Z.to_N x)) (newL P r rs).
