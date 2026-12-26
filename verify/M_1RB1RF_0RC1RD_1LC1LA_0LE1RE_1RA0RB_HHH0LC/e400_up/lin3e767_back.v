From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_row lin3e584_plan lin3e584_row lin3e641_seed lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_rules lin3e650_root lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready lin3e763_chain lin3e763_facts lin3e764_clock lin3e764_frame lin3e765_back lin3e766_roll lin3e766_view lin3e767_four lin3r_rules.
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
From L3 Require Import lin3e41_tow lin3e584_row lin3e584_plan lin3e570_row lin3e642_pay lin3e565_seed lin3e644_transfer lin3e647_price lin3e648_rules lin3e641_seed lin3e565_tail lin3e650_root lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready lin3e763_chain lin3e763_facts lin3e764_frame.
Import ListNotations.
From L3 Require Import lin3e764_clock.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
From L3 Require Import lin3e766_view lin3e766_roll lin3e765_back.
Local Open Scope nat_scope.
Local Opaque retryTest retryRow retryParent.
From L3 Require Import lin3e767_four.
Local Open Scope nat_scope.
Fixpoint aboveTests k z : Prop :=
 match z with
 | 0 => fourthTest k
 | S i => let d:=profile k (S i) in let r:=amount k (S i) in let m:=indexAge k i in
          aboveTests k i /\ retryTest d r (3+S i) m (limitAt d r m)
 end.
Fixpoint aboveRuns k z T :=
 match z with
 | 0 => fourthRear k [] T
 | S i => let d:=profile k (S i) in let r:=amount k (S i) in let m:=indexAge k i in
          aboveRuns k i (retryRow d r (limitAt d r m) m T)
 end.
Lemma ordinary_to_third n z a R c :
 let k:=level n in k=z+a+7 -> aboveTests k z ->
 callerState n (windowRows k z) (profile k (S z)) (amount k (S z)) R (indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ thirdStart n (aboveRuns k z R) dst.
Proof.
 induction z as [|i IH] in a,R,c |- *;intros k E Tests Start.
 { exact (fourth_only n a R [] c E Tests Start). }
 pose proof (carry_frame n i i (S a) ltac:(fold k;lia) (le_n i)) as Frame. fold k in Frame.
 cbn [aboveTests aboveRuns] in Tests |- *.
 unfold indexAge in *. cbn [ordinary] in Start.
 destruct (ordinary k i) as [m site] eqn:Ord. cbn [fst] in Tests,Start |- *.
 destruct Frame as (L & H & U & V). destruct Tests as [Low Test].
 set (d:=profile k (S i)) in *. set (r:=amount k (S i)) in *.
 set (u:=limitAt d r m) in *.
 set (D:=windowRows k i). fold k D d r in H,U,V.
 assert (K:7<=k) by lia.
 pose proof (generated_facts k (S i) (S a) ltac:(lia) ltac:(lia)) as F.
 pose proof (profile_rules k (S i) _ _ _ 5 K ltac:(lia) F ltac:(lia)) as Rules.
 pose proof (provision_bounds k _ _ _ K (proj1 F) (proj1 Rules)) as G.
 fold d r in Rules,G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec d r m) as P. fold u in P.
 pose proof (left_enough (S a)) as T.
 destruct (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) L G Rules (proj1 V) P) as (B & Small).
 assert (Pay:forall l,thirdDate (thirdLength u)<=l<u -> rowFund d r l).
 { intros l Y. exact (proj1 (proj2 (proj2 Rules)) _ (proj2 (proj2 P) l (proj2 Y))). }
 pose proof (walking_clock n D (dP d) (rowIn d r) m (horizonX k) K (computed_second k K) H U) as Walk.
 destruct (return_caller n D d r u _ _ R [] c ltac:(lia) Small Pay Start)
   as (v & w & Run & End & Out).
 destruct (retry_row _ _ _ (3+S i) u m R w v [] (clock_flexible _ _ _ _) Walk
    ltac:(lia) P (ready_higher k (S i) _ (S a) _ _ K ltac:(lia) F ltac:(lia))
    Test End Out) as (mid & Move & At).
 specialize (IH (S a) (retryRow d r u m R) mid ltac:(fold k;lia) Low).
 fold k in IH. unfold indexAge in IH. rewrite Ord in IH.
 destruct (IH At) as (dst & Last & Done).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ Move Last)) Done).
Qed.
