From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e579_age lin3e579_speed lin3e572_depth lin3e579_capital lin3e584_row lin3e584_plan lin3e584_test.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma take_credit k y D q z :
 let f:=planned k y D q z in
 (0<=cash f)%Z ->
 (S (dh (desc f))<=speed (rowIndex z)*3 -> enoughAge (desc f) (base f) 0) ->
 initialCredit k z.
Proof.
 intros f H A. cbv beta iota zeta delta [f cash desc base planned] in H,A.
 exact (conj H A).
Qed.
