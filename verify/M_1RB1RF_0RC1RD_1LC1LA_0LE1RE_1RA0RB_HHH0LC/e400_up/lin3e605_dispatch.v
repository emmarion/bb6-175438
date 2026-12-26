From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e605_split lin3e476_step lin3e401_scale lin3e597_height lin3e584_plan lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition inRange k bare j gd :=
 let p:=contactHeight k in let e:=altitude k 1 in
 p+3<=reserve_at bare j /\ (Z.of_nat gd<=p4 (e-3))%Z /\ far_scale e (farSize bare j).
