From L3 Require lin3e584_plan lin3e584_space.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_plan lin3e584_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount.
Local Open Scope nat_scope.
Local Opaque lin3e476_step.reserve_at.
Fixpoint paidDepth k I d :=
 match d with
 | 0=>0
 | S z=>if altitude k (S z)+3<=?I then S z else paidDepth k I z
 end.
Definition startDepth k I := paidDepth k I (k-6).
Lemma depth_test k I d : altitude k 0+3<=I ->
 let z:=paidDepth k I d in
 z<=d /\ altitude k z+3<=I /\ (z=d \/ I<altitude k (S z)+3).
Proof.
 intro H. induction d as [|d IH];[cbn [paidDepth];auto|].
 cbn [paidDepth]. destruct (altitude k (S d)+3<=?I) eqn:E.
 - apply Nat.leb_le in E. auto.
 - apply Nat.leb_gt in E. destruct IH as (L & B & Q). split;[lia|]. split;[exact B|]. right.
   destruct Q as [Q|Q];[rewrite Q;exact E|exact Q].
Qed.
Theorem depth_iff k I t : altitude k 0+3<=I ->
 (t<=startDepth k I <-> t<=k-6 /\ altitude k t+3<=I).
Proof.
 intro H. destruct (depth_test k I (k-6) H) as (L & B & C).
 unfold startDepth. split.
 - intro T. pose proof (altitude_mono k _ _ T). lia.
 - intros [T U]. destruct (le_dec t (paidDepth k I (k-6))) as [P|P];[exact P|].
   pose proof (altitude_mono k (S (paidDepth k I (k-6))) t ltac:(lia)). lia.
Qed.
