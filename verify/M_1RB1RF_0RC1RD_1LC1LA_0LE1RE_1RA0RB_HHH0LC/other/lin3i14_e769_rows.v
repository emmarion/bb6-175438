From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e570_row lin3e584_plan lin3e584_row lin3e626_kind lin3e635_stream lin3e636_base lin3e636_ports lin3e637_depth lin3e638_launch lin3e640_edge lin3e640_stop lin3e642_clock lin3e642_pay lin3e650_root lin3e653_start lin3e666_tail lin3e674_clock lin3e762_edge lin3e763_chain lin3e763_facts lin3e764_clock lin3e764_edge lin3e764_upper lin3e765_back lin3e766_rows lin3e767_back lin3e767_four lin3e767_rows lin3e768_choose lin3i14_e626_kind lin3i14_e655_edge lin3i14_e764_frame lin3i14_e764_keep lin3i14_e764_pass lin3i14_e765_high lin3i14_e765_rows lin3i14_e766_rows lin3i14_e766_upper lin3r_rules.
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
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3b2_rle lin3e570_row lin3e635_stream lin3e636_ports lin3e637_depth lin3e636_base lin3e638_launch lin3e640_stop lin3e640_edge lin3e642_pay lin3e642_clock lin3e650_root lin3e653_start lin3i14_e655_edge lin3e666_tail lin3e674_clock lin3e762_edge lin3e763_chain lin3e763_facts lin3e764_upper lin3i14_e764_pass lin3i14_e764_frame lin3e764_edge.
Import ListNotations.
From L3 Require Import lin3i14_e764_keep lin3e764_clock.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lin3e634_seed.next_input lin3e695_turn.firstTest finalPrice deepState.
From L3 Require Import lin3i14_e765_high lin3e765_back.
Local Open Scope nat_scope.
Local Opaque lin3e766_roll.retryTest lin3e766_view.retryRow lin3e766_view.retryParent.
From L3 Require Import lin3i14_e765_rows lin3i14_e766_upper.
Local Open Scope nat_scope.
Local Opaque lin3e550_first.firstPrice horizonX horizonY present phaseStart lin3e653_site.update suffix lastTail windowRows visitDate rowIn clockState lin3e729_inner.beforeTwo lin3e766_upper.nextRuns.
From L3 Require Import lin3e766_rows lin3i14_e766_rows lin3e767_four lin3e767_back.
Local Open Scope nat_scope.
Local Opaque thirdStart aboveRuns.
From L3 Require Import lin3e767_rows lin3e768_choose.
Local Open Scope nat_scope.
Local Opaque rear.
Definition tenAfter n z a dst (Info:list run -> list run -> Prop) :=
 let D:=windowRows (level n) z in
 let k:=level n in let d:=profile k (S z+a) in
 let r:=match a with 0=>originR k z | S b=>exitPayAt k z b end in
 let A:=phaseStart n D (originD k z) (originR k z) in
 let B:=match a with
 | 0=>clockState n D (dP d) (rowIn d r)
 | S b=>deepState (profile k) (S (S z)) (entryPay k z) b A end in
 let q:=S (Pnx (dP d)) in
 exists s p rho v R w,rho<4 /\ payBand p q v /\
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 B R 10 w dst /\ atTen d r (lastPhase a) v w /\ Info R (rear k (aboveSaved k z a w R)).
Theorem info_to_third n z a c Info :
 let k:=level n in k=z+a+7 ->
 tenAfter n z a c Info ->
 aboveTests k z -> shiftTests k z a ->
 exists R w site dst,Info R (rear k (aboveSaved k z a w R)) /\ preservedZ k z a w R /\ lastTail k (k-7) R /\
 c -[tm]->+ site /\ pinnedZ z n (selectZ k z) R site /\
 c -[tm]->* dst /\ thirdStart n (aboveSaved k z a w R) dst.
Proof.
 intros k E (s & p & rho & v & R & w & Lo & Pay & Rear & C & H & Data) Base High.
 fold k in Pay,Rear,C,H,Data.
 assert (Tail:lastTail k (k-7) R).
 { replace (k-7) with (z+a) by lia.
   exists s,p,rho,v. exact (conj Lo (conj Pay Rear)). }
 pose proof (ordinary_to_third n z a) as Back.
 assert (Finish:forall R c,callerState n (windowRows k z) (profile k (S z))
   (amount k (S z)) R (indexAge k z) [] c ->
   exists dst,c -[tm]->* dst /\ thirdStart n (aboveRuns k z R) dst)
   by exact (fun R c=>Back R c E Base).
 clear Back.
 enough (exists site dst,c -[tm]->+ site /\ pinnedZ z n (selectZ k z) R site /\
    c -[tm]->* dst /\ thirdStart n (aboveSaved k z a w R) dst) as (obs & dst & ProofPath).
 { exists R,w,obs,dst. split;[exact Data|]. split;[exists s,p,rho,v;exact (conj Lo (conj Pay (conj Rear H)))|]. exact (conj Tail ProofPath). }
 unfold shiftTests,indexAge in High. unfold aboveSaved,shiftRuns,indexAge. unfold indexAge in Finish.
 pose proof (proj1 H) as P. clear H.
 pose proof (carry_frame n z z a E (le_n z)) as V. fold k in V.
 unfold selectZ. replace (k-7-z) with a by lia.
 destruct (ordinary k z) as [m site].
 destruct V as (L & Clock & Paid & V).
 fold k in Clock,Paid,V.
 set (D:=windowRows k z) in *. assert (Len:length D=S (S (S z))) by apply window_length.
 pose proof (window_upper k z a D _ m E Len (computed_second k ltac:(lia)) Clock) as U.
 destruct a as [|b].
 - rewrite Nat.add_0_r in C,P. assert (M:m=10) by (pose proof (left_enough 0);lia).
   subst m. destruct (proj2 V _ _ _ C P) as (obs & Path & Pin).
   rewrite Nat.add_0_r.
   destruct (Finish (runsZ (dP (profile k (S z))) w R) c (clock_flexible _ _ _ _ R 10 w c _ [] C eq_refl))
     as (dst & Run & Done).
   exists obs,dst. exact (conj Path (conj Pin (conj Run Done))).
 - pose proof (fifth_time b) as F.
   pose proof (frame_timeZ k z) as T. fold D in T.
   assert (I0:S (length D)=3+S z) by lia.
   rewrite <-I0 in T.
   destruct (pin_passZ z n k b (S z) _ _ 3 m _ (length D) (visitDate D) _ eq_refl
     ltac:(lia) ltac:(lia) (or_introl eq_refl) I0 T
     (generated_facts k (S z) (S b) ltac:(lia) ltac:(lia)) V ltac:(lia))
     as (B & J & G & W).
   rewrite (Nat.add_succ_r (S z) b) in P.
   assert (Time:timedZ z (S (S (length D))) (shiftedDate (visitDate D) 3)).
   { rewrite I0. replace (S (3+S z)) with (3+S (S z)) by lia.
     pose proof (time_step z (S z) (visitDate D) (le_n _) (frame_timeZ k z)) as A.
     unfold strideZ in A. rewrite Nat.eqb_refl in A. exact A. }
   cbn [locateZ]. unfold strideZ. rewrite Nat.eqb_refl,<-I0.
   destruct (selected_deepZ z n k b (S (S z)) _ B _ _ (S (length D))
     (shiftedDate (visitDate D) 3) _ eq_refl (le_n _) ltac:(lia) ltac:(lia)
     Time G W J R w c C P) as (obs & Path & Pin).
   assert (Pos:0<horizon b 10).
   { destruct b; cbn [horizon]; unfold parent_age;lia. }
   pose proof (generated_facts k (S z) (S b) ltac:(lia) ltac:(lia)) as Facts.
   pose proof (walking_clock n D (dP (profile k (S z))) (rowIn (profile k (S z)) (amount k (S z)))
     m (horizonX k) ltac:(lia) (computed_second k ltac:(lia)) Clock Paid) as Walk.
   destruct (walk_next n k (S z) b _ _ m 3 _ _ _ ltac:(lia) ltac:(lia) Facts
     (proj1 V) (or_introl eq_refl) (clock_flexible _ _ _ _) Walk ltac:(lia)) as (Fl & Wlk).
   destruct (higher_retry z n k b (S (S z)) _ B _ _ (S (length D))
     (shiftedDate (visitDate D) 3) _ eq_refl (le_n _) ltac:(lia) ltac:(lia)
     Time G W J Fl Wlk (proj2 High) R w c C) as (mid & Move & Mid).
   destruct (retry_shift n k (S z) b _ _ m 3 _ _ _ ltac:(lia) ltac:(lia) Facts
     (proj1 V) (or_introl eq_refl) (clock_flexible _ _ _ _) Walk (proj1 High) ltac:(lia) _ mid Mid)
     as (y & Step & At).
   destruct (Finish _ y At) as (dst & Run & Done).
   exists obs,dst. split;[exact Path|]. split;[exact Pin|].
   split;[exact (evstep_trans _ _ _ _ Move (evstep_trans _ _ _ _ Step Run))|].
   rewrite Nat.add_succ_r. exact Done.
Qed.
