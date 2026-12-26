From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e34_tr lin3e573_order lin3e525_tick lin3e227_upper.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition installed d r u j :=
 let P:=dP d in let x:=valueAt d r u j in
 lvOf P (map (valueAt d r u) (seq 0 j),sixGap P,Some (Z.to_N (x-tollL P)),None).
