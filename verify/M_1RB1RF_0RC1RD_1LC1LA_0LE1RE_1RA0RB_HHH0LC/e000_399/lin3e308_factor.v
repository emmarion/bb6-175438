From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e224_class lin3e92_inv lin3e308_gate.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem four_amounts ka i t : (3<=ka)%nat -> largeExp ka i t ->
 amount ka (i+2) (S t) = 1021*amount ka i t /\
 amount ka (i+4) (S t) = 256*1021*amount ka i t /\
 amount ka (i+6) (S (S t)) = 1021*256*1021*amount ka i t /\
 amount ka (i+8) (S (S t)) = 68317413376*amount ka i t.
Proof.
 intros K E. unfold largeExp in E.
 replace (i+8)%nat with (i+6+2)%nat by lia.
 replace (i+6)%nat with (i+4+2)%nat by lia.
 replace (i+4)%nat with (i+2+2)%nat by lia.
 rewrite (amount_two ka (i+2+2+2) (S (S t))), (amount_next ka (i+2+2) (S t)),
  (amount_two ka (i+2) (S t)), (amount_next ka i t); try (unfold expOK;lia).
Qed.
