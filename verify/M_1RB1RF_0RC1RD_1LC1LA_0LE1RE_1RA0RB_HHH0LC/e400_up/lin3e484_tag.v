From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e216_room lin3e354_birth lin3e360_gap lin3e360_pair lin3e89_climb lin3e483_gap lin3e483_uniform lin3e484_form lin3e364_cost lin3e89_tokj lin3e83_law lin3e92_inv lin3e9_unit lin3e484_cash lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma early_source ka i :
 (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 15*early_amount ka i=sArr45 ka i+nArr15 ka i+90.
Proof.
 intros K J. assert (P:(1<=P0K ka)%nat) by (unfold P0K;lia).
 destruct (born (P0K ka) P) as (c & C & _).
 unfold early_amount. rewrite <-(birth_round _ _ P C). exact (sent_identity ka i c K J C).
Qed.
Theorem absolute_rem ka i r :
 (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 15*r=15*(early_amount ka i-2-room_at ka (i+2))-fee15 ka (i+2) ->
 KR (PK ka)+6-3*r=tokJ ka (i+2) 2 /\ r=remT ka (i+2) 2.
Proof.
 intros K J A. pose proof (early_source ka i K J) as E.
 destruct (all_indices ka (i+2) K) as (S1 & _ & T).
 pose proof (tok2_alg ka i ltac:(lia)) as M.
 replace (S (S i)) with (i+2)%nat in M by lia.
 assert (F:KR (PK ka)+6-3*r=tokJ ka (i+2) 2) by (rewrite KR_val by exact K;lia).
 split;[exact F|]. unfold remT. lia.
Qed.
Theorem retreat_rem ka i c y j :
 (3<=ka)%nat -> (i+3<=i0K ka)%nat ->
 birth_cost (P0K ka) c -> Z.of_nat y=sentE ka i c ->
 p4 (S (baseE ka))<=Z.of_nat y -> birth_cost (P0K ka) j ->
 rebate ka i y j=remT ka (i+2) 2 /\
 KR (PK ka)+6-3*rebate ka i y j=tokJ ka (i+2) 2.
Proof.
 intros K J C Y L B.
 assert (A:(startCost ka<=Z.of_nat y)%Z).
 { eapply Z.le_trans;[|exact L]. unfold startCost. apply compare_p4. unfold baseE,PbK. lia. }
 pose proof (initial_charge ka _ K B).
 pose proof (shift_gap ka (i+2) j y K ltac:(lia) ltac:(lia) A) as D.
 pose proof (old_offset ka (i+2) j K ltac:(lia) B) as U. unfold offsetE in U.
 pose proof (old_backoff ka (i+2) K ltac:(lia)) as V.
 assert (T:Z.of_nat y=early_amount ka i).
 { unfold early_amount. rewrite <- (birth_round (P0K ka) c ltac:(unfold P0K;lia) C). exact Y. }
 apply and_comm. apply absolute_rem;[exact K|lia|]. unfold rebate. lia.
Qed.
