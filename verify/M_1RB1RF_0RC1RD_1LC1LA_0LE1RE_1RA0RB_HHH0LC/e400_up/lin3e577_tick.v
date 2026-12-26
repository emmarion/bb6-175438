From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e30_carry.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e41_tow lin3e257_div lin3e230_cost lin3e273_local.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition carries d u g gf :=
 let P:=dP d in
 lin3e273_local.landing d u g /\ 0<=thirdGap P gf /\
 2<=token P u g /\ B0of P (dM d)<=token P u g-2.
Definition goesUp P r z w := forall X, AscV P X r z (Z.to_N X) w.
