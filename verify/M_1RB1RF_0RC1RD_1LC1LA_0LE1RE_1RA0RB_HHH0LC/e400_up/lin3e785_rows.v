From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e570_row lin3e584_plan lin3e584_row lin3e626_kind lin3e637_depth lin3e640_stop lin3e653_start lin3e655_edge lin3e666_tail lin3e674_clock lin3e763_chain lin3e764_clock lin3e764_frame lin3e765_back lin3e767_back lin3e767_four lin3e781_clock lin3e781_fields lin3e781_input lin3e782_ten lin3e783_service lin3e784_clock lin3e784_depth lin3e784_keep lin3e784_prefix lin3e785_deep lin3e785_walk lin3r_rules.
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
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3b2_rle lin3e570_row lin3e637_depth lin3e640_stop lin3e653_start lin3e655_edge lin3e666_tail lin3e674_clock lin3e763_chain lin3e764_frame.
Import ListNotations.
From L3 Require Import lin3e764_clock.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lin3e634_seed.next_input lin3e695_turn.firstTest finalPrice deepState.
From L3 Require Import lin3e765_back.
Local Open Scope nat_scope.
Local Opaque lin3e766_roll.retryTest lin3e766_view.retryRow lin3e766_view.retryParent.
From L3 Require Import lin3e584_row lin3e783_service lin3e784_clock lin3e784_keep lin3e784_prefix lin3e784_depth lin3e781_fields lin3e781_clock lin3e782_ten lin3e781_input lin3e785_walk.
Local Open Scope nat_scope.
Local Opaque lin3e785_last.lastRuns.
From L3 Require Import lin3e626_kind lin3b2_rle lin3e765_back lin3e767_back lin3e767_four lin3e785_deep.
Local Open Scope nat_scope.
Local Opaque earlyRuns aboveRuns thirdStart.
Definition earlySaved k z a w R :=
 let d:=profile k (S z+a) in let r:=finalPrice (profile k) (S z) (prior k z) a in
 let q:=S (Pnx (dP d)) in
 exists s p rho v,rho<4 /\ payBand p q v /\
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\ atTen d r 5 v w.
Definition prepaidRuns k z a :=
 earlyRuns k (S z) a (prior k z) (S (indexAge k z)).
Definition prepaidTests k z a :=
 earlyTests k (S z) a (prior k z) (S (indexAge k z)).
Theorem early_to_third n z a c :
 let k:=level n in k=z+a+7 -> earlyTen n z a c ->
 aboveTests k z -> prepaidTests k z a ->
 exists R w site dst, earlySaved k z a w R /\ lastTail k (k-7) R /\
 c -[tm]->+ site /\ pinnedE z n (selectE k z) R site /\
 c -[tm]->* dst /\ thirdStart n (aboveRuns k z (prepaidRuns k z a w R)) dst.
Proof.
 intros k K (s & p & rho & v & R & w & Lo & Pay & Rear & C & H) Base High.
 fold k in Pay,Rear,C,H.
 assert (Tail:lastTail k (k-7) R).
 { replace (k-7) with (z+a) by lia.
   exists s,p,rho,v. exact (conj Lo (conj Pay Rear)). }
 pose proof (shifted_prefix n z a K) as V. fold k in V.
 pose proof (carry_frame n z z a K (le_n z)) as Frame. fold k in Frame.
 pose proof (ordinary_to_third n z a (prepaidRuns k z a w R)) as Finish. fold k in Finish.
 unfold prepaidRuns,prepaidTests,indexAge in *.
 unfold selectE. replace (k-7-z) with a by lia.
 destruct (ordinary k z) as [m site]. destruct V as (M & T).
 destruct Frame as (_ & Clock & Paid & _).
 pose proof (window_length k z) as L.
 pose proof (initial_time k z) as Time.
 replace (4+z) with (S (length (windowRows k z))) in Time by lia.
 pose proof (first_terms k z a ltac:(lia) (eq_sym K)) as F.
 destruct (select_deep z n k a (S z) (prior k z) _ (S m) (earlyClock n z) (length (windowRows k z)) (firstDate k z) site eq_refl (le_n _)
    ltac:(lia) ltac:(lia) Time F T M R w c C (proj1 H) (proj1 (proj2 H))) as (obs & Path & Out).
 pose proof (walking_clock n (windowRows k z) (dP (profile k (S z)))
   (rowIn (profile k (S z)) (amount k (S z))) m (horizonX k)
   ltac:(fold k;lia) (computed_second k ltac:(lia)) Clock Paid) as Walk.
 pose proof (prepaid_walk _ _ _ _ _ (proj2 (predecessor k z ltac:(lia) ltac:(lia))) Walk) as PW.
 destruct (return_deep z n k a (S z) (prior k z) _ (S m) (earlyClock n z) (length (windowRows k z)) (firstDate k z) site eq_refl (le_n _)
    ltac:(lia) ltac:(lia) Time F T M (prepaid_flexible _ _ (clock_flexible _ _ _ _)) PW High
    R w c C (proj1 H) (proj1 (proj2 H))) as (mid & Run & At).
 destruct (Finish mid K Base At) as (dst & Step & Done).
 exists R,w,obs,dst. split.
 - exists s,p,rho,v. exact (conj Lo (conj Pay (conj Rear H))).
 - exact (conj Tail (conj Path (conj Out (conj (evstep_trans _ _ _ _ Run Step) Done)))).
Qed.
