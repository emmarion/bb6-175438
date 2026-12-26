From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e83_law lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma factor2 w t : 2*Z.of_nat w<=t ->
 exists z,p2 t=p4 w*z.
Proof.
 intro H. exists (2^(t-2*Z.of_nat w)).
 rewrite p2_pow,p4_eq. change 4 with (2^2).
 rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia.
Qed.
