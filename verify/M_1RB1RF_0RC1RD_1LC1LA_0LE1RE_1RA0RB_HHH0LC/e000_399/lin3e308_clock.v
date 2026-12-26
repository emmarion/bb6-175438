From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e259_block lin3e224_class lin3e92_inv lin3e308_gate lin3e308_factor lin3e308_narrow.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma meter_step ka A Q : (3<=ka)%nat -> (2<=A)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 meter ka A (S Q) = 68317413376*meter ka A Q.
Proof.
 intros K L E. unfold meter.
 replace (indexAt A (S Q)) with (indexAt A Q+8)%nat by (unfold indexAt,pairsAt;lia).
 replace (waitingAt A (S Q)) with (S (S (waitingAt A Q))) by (unfold waitingAt;lia).
 exact (proj2 (proj2 (proj2 (four_amounts _ _ _ K E)))).
Qed.
Lemma five_exp Q : largeExp 5 (indexAt 8 Q) (waitingAt 8 Q).
Proof. unfold largeExp,indexAt,pairsAt,waitingAt. lia. Qed.
Lemma five_rise Q R : (Q<=R)%nat -> meter 5 8 Q <= meter 5 8 R.
Proof.
 intros L. induction L as [|R L IH];[lia|].
 rewrite meter_step by (try apply five_exp; lia).
 assert (P:0<meter 5 8 R).
 { unfold meter,amount. apply lin3e92_inv.Yq_pos;try lia.
   unfold expOK,indexAt,pairsAt,waitingAt. lia. }
 lia.
Qed.
