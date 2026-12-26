From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e35_kap lin3e92_inv lin3e701_range.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shiftedBand ka i j :=
 let X:=4^Z.of_nat (PK ka) in 16*X<4*remT ka i j /\ deficit ka i j<=22*X.
