From L3 Require lin3e371_end lin3e565_chain lin3h12_route.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e521_scale lin3e551_read lin3e558_quiet lin3e558_action lin3e558_chain lin3e565_seed lin3e566_stream lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e570_ready lin3e570_block lin3e570_chain lin3e566_core lin3e257_budget lin3e258_forecast lin3e274_return lin3e281_clear lin3e280_gap lin3e540_visit lin3e582_tick lin3e582_route lin3e582_child lin3e582_rows lin3e582_flow lin3e552_scan lin3e565_pass lin3e561_cash lin3e583_lift lin3e583_block.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Lemma action_still P r a p z b e w : actionAt P r a p z b e w -> p=e -> Rise P r z w /\ a=b.
Proof.
 intros H E. destruct H.
 - split;[assumption|reflexivity].
 - exfalso. pose proof (short_grows j p). unfold e in E. lia.
 - exfalso. unfold dbHeight,lin3e371_end.endHeight in E. lia.
Qed.
Lemma rows_still P f k : forall u a p z b w g,
 rowActions P f u k a p z b p w -> a=b /\ routeActionsD P f u k a p g z a p g w.
Proof.
 induction k as [|k IH];intros u a p z b w g A.
 - destruct A as (-> & _ & ->). split;[reflexivity|]. repeat split;reflexivity.
 - destruct A as (c & i & t & V & R).
   pose proof (route_order _ _ _ _ _ _ _ _ (include_action _ _ _ _ _ _ _ _ V)) as O1.
   pose proof (lin3e565_chain.actions_order _ _ _ _ _ _ _ _ _ _ R) as O2.
   assert (i=p) by lia. subst i.
   destruct (action_still _ _ _ _ _ _ _ _ V eq_refl) as (Ri & ->).
   destruct (IH _ _ _ _ _ _ g R) as (-> & T). split;[reflexivity|].
   exists b,p,g,t. split;[|exact T].
   exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri)).
Qed.
Theorem transfer_routeD d r rs g gf a p y z b e h w :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 scanned d r rs -> (4100<=g)%N -> reserved d (lastPaid P r rs) g gf ->
 routeAtD (Pnx P) (further P (lastPaid P r rs) g gf) a p y z b e h w ->
 routeAtD P r a p y (lvOf P s::z) b e h (lvOf P (afterCarry P r rs g)::w).
Proof.
 intros P s S1 J Pay.
 assert (C:readyRow d r rs (sixGap P) g gf).
 { split;[exact S1|]. split;[exact (conj eq_refl J)|].
   rewrite <-(proj2 (proj2 S1)). exact (conj (proj1 Pay) (proj1 (proj2 Pay))). }
 destruct S1 as (B & F & L).
 assert (T:further P (lastPaid P r rs) g gf=forecast d r (brief s)).
 { unfold P,s. rewrite L. reflexivity. }
 assert (U:afterCarry P r rs g=empty_row d r s (coin d r s)).
 { unfold P,s,afterCarry. rewrite L. reflexivity. }
 intro A. destruct A as [db p y z w V|f ds row ss p y j D S0 M|ds ss Q x v p y q D0 B0 D Y].
 - exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (reserved_up d r rs g gf z w B (conj eq_refl J) F Pay V)).
 - rewrite T in S0 |- *. rewrite U.
   refine (lin3h12_route.exitD P r d (f::ds) s (row::ss) p y eq_refl _ M).
   exact (conj C (conj D S0)).
 - rewrite T in D |- *. rewrite U.
   exact (lin3h12_route.frozenD P r (d::ds) (s::ss) Q x v p y (route_drive _ _ _ _ _ _ _ _ _ _ _ C D) Y).
Qed.
Lemma row_transferD d r rs x g gf a p y t b e h v :
 let P:=dP d in RegA P -> scanned d r rs -> lastPaid P r rs=x ->
 (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 routeAtD (Pnx P) (further P x g gf) a p y t b e h v ->
 exists w m,routeAtD P r a p y (lvOf P (rs,sixGap P,Some g,Some gf)::t) b e h w /\
 stocked P (dM d) w /\ visible w=(m,returnGap P x g,None,None) /\ tl w=v /\
 observed P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) w.
Proof.
 intros P R B <- F L A V.
 pose proof (max_width d (proj1 (proj1 B))) as M.
 pose proof (credited _ _ _ (proj1 B)) as J.
 pose proof (return_reserve P (dM d) (lastPaid P r rs) g R M J (proj1 (proj2 L))) as Z0.
 assert (D:reserved d (lastPaid P r rs) g gf) by exact (conj L (conj A Z0)).
 exists (lvOf P (afterCarry P r rs g)::v). eexists.
 split;[exact (transfer_routeD d r rs g gf a p y t b e h v B F D V)|].
 split;[exact (route_stock d r rs g gf v D)|].
 unfold afterCarry. rewrite visible_row. split;[reflexivity|]. split;[reflexivity|].
 eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Theorem route_four_detailD d r h G z a p y t b e g v :
 RegA (dP d) -> h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAtD (Pnx (dP d)) (sentAt d r h G) a p y t b e g v ->
 exists w s,routeActionsD (dP d) (rowIn d r) h 3 a p y z a p y s /\
   routeAtD (dP d) (rowIn d r (h+3)) a p y s b e g w /\ tl w=v /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (row_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 destruct (row_transferD d _ _ _ _ _ a p y t b e g v R Q (proj1 (price_position d r (h+3) M))
    C L B V) as (w & m & U & K & P & X & O1).
 rewrite <-Z0 in U,O1. exists w,s.
 split;[exact (proj2 (rows_still _ _ _ _ _ _ _ _ _ y W))|]. split;[exact U|]. split;[exact X|].
 replace (h+4) with (S (h+3)) by lia.
 pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
 exact (conj I0 (conj (row_clock _ _ _ _ _ I0 (ex_intro _ m P)) X)).
Qed.
Theorem route_fourD d r h G z a p y t b e g v :
 RegA (dP d) -> h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAtD (Pnx (dP d)) (sentAt d r h G) a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) h 4 a p y z b e g w /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V. destruct (route_four_detailD _ _ _ _ _ _ _ _ _ _ _ _ _ R H F E V) as (w & s & A & B & T & L).
 exists w. split;[|exact L].
 apply (lin3h12_route.actions_joinD _ _ 3 h 1 _ _ _ _ a p y s _ _ _ _ A).
 exists b,e,g,w. split;[exact B|]. repeat split;reflexivity.
Qed.
Lemma route_oneD d r h z t a p y b e g v :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 overRow d r h z t ->
 routeAtD (Pnx (dP d)) (childClock d r h) a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) (thirdDate h) 4 a p y z b e g w /\
    overRow d r (S h) w v.
Proof.
 intros R F T V. unfold overRow in *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))).
 exact (route_fourD d r (localDate (S h)) (rowGap d r h) z a p y t b e g v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V).
Qed.
Theorem route_chainD d r h q z t a p y b e g v :
 RegA (dP d) -> (forall i,i<=h+q -> routePaid d r i) ->
 overRow d r h z t ->
 routeActionsD (Pnx (dP d)) (childClock d r) h q a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) (thirdDate h) (4*q) a p y z b e g w /\
    overRow d r (h+q) w v.
Proof.
 intro R. revert h z t a p y. induction q as [|q IH];intros h z t a p y F T V.
 - destruct V as (-> & -> & -> & ->). rewrite Nat.add_0_r. exists z. split;[repeat split;reflexivity|exact T].
 - destruct V as (c & j & y1 & u & W & A).
   destruct (route_oneD d r h z t a p y c j y1 u R (fun i H=>F i ltac:(lia)) T W) as (s & Y & L).
   destruct (IH (S h) s u c j y1 (fun i H=>F i ltac:(lia)) L A) as (w & J & B).
   exists w. replace (h+S q) with (S h+q) by lia. split;[|exact B].
   replace (4*S q) with (4+4*q) by lia. apply (lin3h12_route.actions_joinD _ _ 4 _ (4*q) _ _ _ _ c j y1 s _ _ _ _ Y).
   replace (thirdDate h+4) with (thirdDate (S h)) by (unfold thirdDate;lia). exact J.
Qed.
