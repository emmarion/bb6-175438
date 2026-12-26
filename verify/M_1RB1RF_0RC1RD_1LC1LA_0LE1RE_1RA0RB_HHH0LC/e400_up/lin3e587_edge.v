From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e570_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition inRange d r u := (dlo d<=r /\ rowPrice d r u<=dM d)%Z.
