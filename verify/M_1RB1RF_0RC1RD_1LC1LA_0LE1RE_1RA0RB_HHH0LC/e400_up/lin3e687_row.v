From L3 Require lin3e41_tow lin3e521_scale lin3e550_first lin3e572_real lin3e573_guard lin3e578_four lin3e583_depth lin3e584_plan lin3e584_row lin3e584_space lin3e588_cost lin3e597_cut lin3e601_four lin3e641_early lin3e642_pay lin3e686_chain lin3e687_link.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e521_scale lin3e583_depth lin3e584_row lin3e584_plan lin3e584_space lin3e588_cost lin3e642_pay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
From L3 Require Import lin3e550_first lin3e573_guard lin3e597_cut lin3e641_early lin3e686_chain lin3e578_four lin3e601_four lin3e687_link.
Local Open Scope nat_scope.
Definition dbAt k z := dbHeight (dP (profile k z)) (altitude k z).
Lemma funded_links k I x y z :
 7<=k -> firstPrice k x -> thirdLimit k x y -> z+6<=k ->
 altitude k z+3<=I ->
 forall t,t<z -> routeLink I (fundedPlan k y t) (fundedPlan k y (S t)).
Proof.
 intros K X Y Z0 C t L. pose proof (altitude_mono k (S t) z L) as M.
 destruct (Nat.eq_dec t 0) as [->|T].
 - apply (first_link k (k-7));try lia.
   exact (proj2 (third_room k (k-7) x y ltac:(lia) X Y)).
 - set (a:=k-6-S t).
   pose proof (full_link k t (S a) I K ltac:(lia) ltac:(unfold a;lia)
     (ready_all k t (S a) K ltac:(lia) ltac:(unfold a;lia)) ltac:(lia)) as G.
   rewrite shrink_left in G.
   replace (fundedPlan k y t) with (rowAt k t (visits_left (S a)));[exact G|].
   destruct t;[lia|]. unfold fundedPlan,a. replace (k-6-S t) with (S (k-6-S (S t))) by lia.
   reflexivity.
Qed.
Lemma combined_links k I x y z :
 let rows:=prependRows k x (fundedPlan k y) in
 7<=k -> firstPrice k x -> thirdLimit k x y -> z+6<=k ->
 altitude k z+3<=I ->
 forall t,t<S (S z) -> routeLink I (rows t) (rows (S t)).
Proof.
 intros rows K X Y L C. pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as H.
 change (nextHeight k<=altitude k z) in H.
 pose proof (first_links k x y I K X Y ltac:(lia)) as F.
 intros [|[|t]] T.
 - exact (F 0 ltac:(lia)).
 - pose proof (F 1 ltac:(lia)) as G.
   change (routeLink I (lin3e572_real.thirdData k x) (fourthData k y)) in G.
   rewrite <-(initial_plan k y 0 0) in G. exact G.
 - exact (funded_links k I x y z K X Y L C t ltac:(lia)).
Qed.
