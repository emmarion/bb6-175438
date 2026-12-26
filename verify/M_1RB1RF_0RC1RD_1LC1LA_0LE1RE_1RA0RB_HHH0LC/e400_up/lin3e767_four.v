From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e550_first lin3e565_seed lin3e565_tail lin3e570_row lin3e573_guard lin3e584_plan lin3e584_row lin3e601_four lin3e641_early lin3e641_seed lin3e642_call lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_initial lin3e650_pair lin3e650_root lin3e653_find lin3e653_site lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready lin3e766_base lin3e766_roll lin3e766_view lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e642_pay lin3e642_call lin3e565_seed lin3e644_transfer lin3e647_price lin3e641_seed lin3e565_tail lin3e650_root lin3e573_guard lin3e601_four lin3e641_early lin3e650_pair lin3e648_initial lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready.
Import ListNotations.
From L3 Require Import lin3e653_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
From L3 Require Import lin3e766_view lin3e766_roll.
Local Open Scope nat_scope.
Local Opaque retryTest retryRow retryParent.
From L3 Require Import lin3e766_base.
Local Open Scope nat_scope.
Definition thirdStart n R :=
 let k:=level n in
 callerState n (prefix2 k) (profile k 0) (amount k 0) R (thirdLength (horizonY k)) [].
Definition fourthTest k :=
 retryTest (profile k 0) (amount k 0) 3 (thirdLength (horizonY k)) (fourthAge k).
Definition fourthRear k w R :=
 fourthRuns k (runsZ (Pnx (dP (profile k 0))) w R).
Theorem fourth_only n a R w c :
 let k:=level n in let D:=frameRows k in let m:=thirdLength (fourthAge k) in
 let d:=profile k 1 in let r:=amount k 1 in
 k=a+7 -> fourthTest k -> callerState n D d r R m w c ->
 exists dst,c -[tm]->* dst /\ thirdStart n (fourthRear k w R) dst.
Proof.
 intros k D m d r E Pay Start. assert (K:7<=k) by lia.
 set (x:=horizonX k). set (y:=horizonY k). set (u:=fourthAge k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 pose proof (proj2 (third_room k a x y E X Y)) as T.
 change (visits_left (S a)<=thirdLength y) in T.
 pose proof (proj1 (initial_rules k a 5 E)) as V.
 pose proof (fourth_limit n a x y E X Y) as H.
 pose proof (left_enough (S a)) as L.
 pose proof (provision_bounds k 0 _ _ K (proj1 (fourth_facts k a E)) (proj1 V)) as G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength y)) as P.
 change (priceStop (profile k 0) (amount k 0) (thirdLength y) u) in P.
 destruct (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) T G V H P) as (B & Small).
 pose proof (third_tail x ltac:(pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X)));lia)) as R0.
 assert (Y0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);change (visits_left (S a)<=(y-9)/4) in T;lia).
 pose proof (third_tail y Y0) as Ty.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _)) as A.
 assert (Walk:walkingVisits (dP (profile k 0)) (rowIn (profile k 0) (amount k 0)) (thirdLength y)
   (callerState n (prefix2 k) (profile k 0) (amount k 0))).
 { refine (walking_clock n (prefix2 k) _ _ _ x K X _ _).
   - change (thirdDate (thirdDate (thirdLength y))<=x).
     pose proof (proj1 (proj2 Y)). unfold thirdDate in *. lia.
   - split.
     + intros i I. change (i<=thirdDate (thirdLength y)) in I.
       exact (link_paid _ _ _ (A 0 ltac:(lia)) i (Nat.le_trans _ _ _ I (Nat.le_trans _ _ _ (proj1 Ty) (proj1 (proj2 Y))))).
     + exact (conj (link_paid _ _ _ (A 1 ltac:(lia))) I). }
 assert (Fund:forall i,thirdDate (thirdLength u)<=i<u -> rowFund (profile k 0) (amount k 0) i).
 { intros i I. exact (proj1 (proj2 (proj2 V)) _ (proj2 (proj2 P) i (proj2 I))). }
 destruct (return_caller n (prefix2 k) (profile k 0) (amount k 0) u d r R w c ltac:(lia)
    Small Fund Start) as (v & z & Run & End & Out).
 destruct (retry_row _ _ _ 3 u (thirdLength y) R z v w (clock_flexible _ _ _ _) Walk
    ltac:(lia) P (ready_higher k 0 _ (S a) _ _ K ltac:(lia) (fourth_facts k a E) ltac:(auto))
    Pay End Out) as (mid & Move & At).
 exists mid. exact (conj (evstep_trans _ _ _ _ Run Move) At).
Qed.
