From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e259_block lin3e224_class.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma forward_exp ka A Q a : 2<=A ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 largeExp ka (indexAt A (Q+a)) (waitingAt A (Q+a)).
Proof. unfold largeExp,indexAt,pairsAt,waitingAt. lia. Qed.
