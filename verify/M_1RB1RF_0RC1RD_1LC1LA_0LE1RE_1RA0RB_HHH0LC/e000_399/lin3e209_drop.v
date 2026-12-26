From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e205_arrival lin3e205_pair lin3e208_gaps lin3e203_ret lin3e209_supply.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition afterV ka i x y u c :=
 let p:=P0K ka in let a:=S (S i) in
 let I:=(arriveV ka a-Z.of_nat (gap4 ka a u c))%Z in
 remains (tsize p) (markV p I) (beyondDb ka i x y).
