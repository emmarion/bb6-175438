From L3 Require lin3e221_loop lin3e565_tail lin3e584_plan lin3e584_row lin3e636_base lin3e641_early lin3e641_seed lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_initial lin3e650_pair lin3e653_find lin3e653_site lin3e653_start lin3e654_keep lin3e654_pair lin3e763_chain lin3e764_base lin3e764_keep lin3e784_parent.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e565_tail lin3e584_plan lin3e584_row lin3e636_base lin3e641_seed lin3e641_early lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_initial lin3e653_find lin3e653_site lin3e653_start lin3e654_keep lin3e763_chain lin3e764_keep lin3e764_base lin3e650_pair lin3e654_pair.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque amount horizonX horizonY limitAt lin3e570_row.rowFund lin3e583_block.routePaid lin3e39_inst.lamT lin3e632_row.exactRow lin3e570_row.present.
From L3 Require Import lin3e784_parent.
Local Open Scope nat_scope.
Lemma base_parent n a :
 let k:=level n in k=a+7 ->
 fromParent n 0 (fourthSite k) (windowRows k 0) (profile k 1) (amount k 1) (thirdLength (fourthAge k)).
Proof.
 intros k E. assert (K:7<=k) by lia.
 set (x:=horizonX k). set (y:=horizonY k). set (u:=fourthAge k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 pose proof (proj2 (third_room k a x y E X Y)) as T.
 change (visits_left (S a)<=thirdLength y) in T.
 pose proof (proj1 (initial_rules k a 5 E)) as V.
 pose proof (pin_fourth n a E) as H.
 pose proof (left_enough (S a)) as L.
 pose proof (provision_bounds k 0 _ _ K (proj1 (fourth_facts k a E)) (proj1 V)) as G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength y)) as P.
 change (priceStop (profile k 0) (amount k 0) (thirdLength y) u) in P.
 pose proof (proj1 (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) T G V (proj1 H) P)) as B.
 pose proof (narrow n _ 2 (visitDate (prefix2 k)) (profile k 0) (amount k 0) _ _ 5 u K eq_refl eq_refl
   (before_shift (prefix2 k) ltac:(change (2<=3);lia)) H V P ltac:(lia) (proj1 G)) as W.
 refine (parent_stop 0 n _ (prefix2 k) _ _ u _ _ ltac:(lia) (proj1 W) _ _).
 - intros R w c State Pr. destruct (proj2 W R w c State Pr) as (dst & Path & Hit).
   exists dst. split;[exact Path|]. unfold pinnedZ. rewrite fourth_date. exact Hit.
 - intros i I. exact (proj1 (proj2 (proj2 V)) _ (proj2 (proj2 P) i (proj2 I))).
Qed.
