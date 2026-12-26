From L3 Require lin3e224_cross lin3e507_bill lin3e512_hit.
From Coq Require Import Arith Lia NArith ZArith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e507_bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_hit lin3e224_cross.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Definition witness ka d := (ka+height d-1)%nat.
Definition fullRange ka d u :=
 0<=realHit ka d u /\ 2*realHit ka d u<=5*4^Z.of_nat (qHigh ka).
