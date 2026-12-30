(* The drop at the end of a funded row. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e37_to_e127_toti e38_to_e239_charge
 e39_to_e311_floor e39_to_w48_pow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e620_drop.
Import lin3e366_train lin3e93_sweep.
Local Open Scope nat_scope.
Definition fundedDrop q e b r c l I j :=
 (Z.of_nat j<=8*p4 q)%Z /\ lin3e233_middle.middle q I /\
 before_drop q (e-2) I j l b r c.
End lin3e620_drop.
