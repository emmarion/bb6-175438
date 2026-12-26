From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e257_measured lin3e504_hist lin3e570_row lin3e227_upper lin3e9_unit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rootFirst k C :=
 let d:=lowD k 3 in let x:=rowPrice d (lin3e504_hist.due k 0) C in
 (tollL (dP d)<=x)%Z \/ (C mod 2=1 /\ (AP (dP d)<x)%Z).
