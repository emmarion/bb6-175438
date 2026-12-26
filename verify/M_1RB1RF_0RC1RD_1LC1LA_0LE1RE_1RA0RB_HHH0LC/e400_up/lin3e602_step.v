From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma debit f t : (0<=t)%Z -> Z.to_nat (Z.of_nat f-t)<=f.
Proof. lia. Qed.
