From L3 Require lin3e537_cross lin3e550_first lin3e583_four lin3e584_row lin3e617_path lin3e619_join lin3e635_stream lin3e637_depth lin3e640_stop lin3e641_early lin3e642_clock lin3e642_pay lin3e762_edge lin3e762_ten lin3e763_chain.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e583_four lin3e584_row lin3e642_pay lin3e550_first lin3e641_early lin3e537_cross lin3e635_stream lin3e640_stop lin3e642_clock lin3e619_join lin3e637_depth.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e762_ten lin3e762_edge lin3e617_path.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.altitude profile lin3e584_plan.amount firstPrice lin3e565_tail.thirdLength visits_left lin3e583_block.routePaid.
From L3 Require Import lin3e763_chain lin3e619_join.
Local Open Scope nat_scope.
Local Opaque windowRows loneAdmission through_age lin3e634_seed.next_input fundedRows lastPrices initialBill finalPrice.
Lemma window_time k z a x :
 k=z+a+7 -> firstPrice k x ->
 clockAt (windowRows k z) (visits_left a)<=x.
Proof.
 intros K X. pose proof (early_limit k (z+a) x K X) as E.
 change (visits_left (S (S (S (z+a))))<=x) in E.
 assert (T:forall D b,clockAt D (visits_left b)=visits_left (length D+b)).
 { intros D. induction D as [|v D IH];intro b;[reflexivity|].
   cbn [clockAt length Nat.add]. rewrite IH,last_age. reflexivity. }
 rewrite T,window_length. exact E.
Qed.
Definition remainingPrices k z a :=
 let d:=originD k z in let r:=originR k z in
 match a with
 | 0=>lastPrices d r 3
 | S b=>let u:=entryPay k z in let f:=profile k (S (S z)+b) in
    let y:=exitPayAt k z b in
    through_age d r 3 (horizon b 10) /\ loneAdmission (profile k (S (S z))) u /\
    fundedRows (profile k) (S (S z)) u b 10 /\ initialBill f y /\ lastPrices f y 5
 end.
Theorem exact_frame k z a : k=z+a+7 ->
 (FrameGuard k z a (windowRows k z) <-> remainingPrices k z a).
Proof.
 intro E. split.
 - intros (_ & _ & T). destruct a as [|b].
   + exact (proj2 (proj2 T)).
   + destruct T as ((_ & _ & _ & _ & F & L & U) & X).
     exact (conj F (conj L (conj U X))).
 - intro P. destruct (window_ready k z a E) as [N U].
   split;[apply window_length|]. split;[exact N|].
   destruct (first_price k ltac:(lia)) as (x & X & _).
   pose proof (window_time _ _ _ _ E X) as H.
   assert (T:forall i,i<=visits_left a ->
    (exists y,firstPrice k y /\ clockAt (windowRows k z) i<=y) /\ due (windowRows k z) i).
   { intros i L. split;[|exact (lin3e619_join.paid_prefix _ _ _ L U)].
     exists x. split;[exact X|]. exact (Nat.le_trans _ _ _ (earlier_clock _ _ _ L) H). }
   destruct a as [|b].
   + destruct (T 10 (left_enough 0)) as [Y A]. exact (conj Y (conj A P)).
   + destruct P as (F & L & B & V).
     destruct (T (parent_age 3 (horizon b 10)) ltac:(pose proof (fifth_time b);lia)) as [Y A].
     split;[|exact V]. split;[lia|]. split;[lia|].
     unfold entryPay,originD,originR in L,B. unfold originD,originR in F.
     exact (conj Y (conj A (conj F (conj L B)))).
Qed.
