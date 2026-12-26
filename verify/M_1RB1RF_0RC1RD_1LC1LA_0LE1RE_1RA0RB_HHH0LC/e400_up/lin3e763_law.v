From L3 Require lin3e570_row lin3e584_plan lin3e584_row lin3e630_seed lin3e635_stream lin3e642_clock lin3e642_fee lin3e642_fund lin3e642_pay lin3e644_drive lin3e644_row lin3e646_variable lin3e762_edge lin3e763_facts lin3e763_prices.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e570_row lin3e584_row lin3e584_plan lin3e642_pay lin3e642_fund lin3e630_seed lin3e635_stream lin3e642_clock lin3e642_fee.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e762_edge.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque altitude profile amount lin3e550_first.firstPrice lin3e565_tail.thirdLength visits_left lin3e583_block.routePaid.
From L3 Require Import lin3e763_prices lin3e763_facts lin3e644_row lin3e644_drive lin3e646_variable lin3e642_fund lin3e642_fee lin3e642_clock.
Local Open Scope nat_scope.
Local Opaque rowFacts lin3e634_seed.next_input lin3e637_depth.fundedRows lin3e583_four.initialBill lin3e640_stop.lastPrices lin3e637_depth.finalPrice fourFund rowFund.
Lemma first_service k z a : k=z+a+7 ->
 let d:=profile k (S z) in let r:=amount k (S z) in
 (forall u,u<visits_left a -> rowFund d r u) /\
 (forall u,u+4<=visits_left a -> fourFund d r u).
Proof.
 intro E. destruct z as [|z].
 - split;[exact (fifth_paid k a E)|exact (fun u=>fifth_four k a u E)].
 - pose proof (generated_facts k (S (S z)) a ltac:(lia) ltac:(lia)) as H.
   exact (proj2 (proj2 (pay_one k (S (S z)) a _ _ ltac:(lia) ltac:(lia) H (lin3e646_variable.row_tests k)))).
Qed.
Theorem window_prices k z a : k=z+a+7 -> remainingPrices k z a.
Proof.
 intro E. destruct (first_service k z a E) as [F G].
 destruct a as [|b].
 - pose proof (left_enough 0).
   split;[exact (G 3 ltac:(lia))|]. intros i L. exact (F i ltac:(lia)).
 - pose proof (fifth_time b) as H. unfold parent_age in H.
   pose proof (left_enough b) as J. rewrite <-left_clock in J.
   split.
   + intros m M. exact (G (3+4*m) ltac:(lia)).
   + pose proof (generated_facts k (S z) (S b) ltac:(lia) ltac:(lia)) as R.
     pose proof (facts_transfer k (S z) (amount k (S z)) b _ 3 ltac:(lia) R
       (or_introl eq_refl) (G 3 ltac:(lia)) (G 7 ltac:(lia))) as U.
     unfold exitPayAt,entryPay,originD,originR.
     exact (pay_deep k b (S (S z)) _ _ (lin3e646_variable.row_tests k) ltac:(lia) ltac:(lia) U).
Qed.
