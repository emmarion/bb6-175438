From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e565_seed lin3e521_scale lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition roomFor d p i n m :=
 spacing (dP d) p /\ p+6<=PEof (dP d) /\ thirdDate m<=n /\ dvHeight (dP d) p+3<=i.
