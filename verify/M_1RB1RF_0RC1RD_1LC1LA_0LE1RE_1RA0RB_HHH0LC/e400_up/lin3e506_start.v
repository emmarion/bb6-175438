From L3 Require lin3e257_budget lin3e366_join lin3e371_drain lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e366_join lin3e371_drain lin3e93_sweep.
Local Open Scope nat_scope.
Definition initialFields j : fields := (0,N.of_nat (j-2),None,None).
Definition reserve ka j :=
 let e:=throughD ka (depthD ka) in
 (p4 (S e)<=Z.of_nat j<=16*p4 e)%Z.
