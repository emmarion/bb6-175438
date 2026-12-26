From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e35_kap lin3e92_inv.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition deficit ka i j := 12*Z.of_nat (PK ka)+16+4*remT ka i j.
