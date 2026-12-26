From L3 Require lin3e565_seed lin3e583_block lin3e584_plan lin3e584_row lin3e635_stream lin3e637_depth lin3e640_stop lin3e642_fee lin3e642_fund lin3e642_pay lin3e642_wide.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e565_seed lin3e583_block lin3e584_row lin3e584_plan.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount altitude lin3e641_seed.bound_age lin3e586_orbit.accountAt.
From L3 Require Import lin3e642_pay.
Local Open Scope nat_scope.
Local Opaque visits_left.
From L3 Require Import lin3e642_wide lin3e642_fund lin3e583_block lin3e635_stream lin3e640_stop lin3e642_fee lin3e637_depth.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund routePaid.
Theorem fifth_last k a :
 k=a+7 -> lastPrices (profile k 1) (amount k 1) 3.
Proof.
 intro E. pose proof (left_enough a).
 split;[exact (fifth_four k a 3 E ltac:(lia))|].
 intros i J. exact (fifth_paid k a E i ltac:(lia)).
Qed.
Lemma left_clock a : horizon a 10=visits_left a.
Proof.
 induction a as [|a IH];[reflexivity|].
 cbn [horizon]. rewrite IH,last_age. unfold thirdDate,parent_age. lia.
Qed.
Lemma fifth_time b : parent_age 3 (horizon b 10)+2=visits_left (S b).
Proof. rewrite left_clock,last_age. unfold parent_age,thirdDate. lia. Qed.
Theorem fifth_through k b :
 k=S b+7 -> through_age (profile k 1) (amount k 1) 3 (horizon b 10).
Proof.
 intros E i U. pose proof (fifth_time b). unfold parent_age in *.
 exact (fifth_four k (S b) (3+4*i) E ltac:(lia)).
Qed.
Theorem fourth_routes k a :
 k=a+7 -> forall i,i<=visits_left a -> routePaid (profile k 0) (amount k 0) i.
Proof.
 intro E. destruct (fourth_paid k a E) as (_ & _ & _ & _ & _ & _ & _ & _ & T & _).
 exact T.
Qed.
