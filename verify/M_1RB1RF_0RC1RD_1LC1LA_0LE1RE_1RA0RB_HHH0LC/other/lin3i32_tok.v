From L3 Require lin3e279_rows lin3h12_route.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e551_read lin3e558_quiet lin3e565_seed lin3e566_stream lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e570_ready lin3e570_block lin3e570_chain lin3e566_core lin3e257_budget lin3e258_forecast lin3e274_return lin3e281_clear lin3e280_gap lin3e582_tick lin3e582_route lin3e582_child lin3e582_flow lin3e582_path lin3e552_scan lin3e561_cash lin3e583_lift lin3e583_block lin3e93_sweep lin3h50_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3h53_stack.
Local Open Scope nat_scope.
Local Notation shortPath := lin3e582_path.shortPath.
Local Notation child_size := lin3e279_rows.child_size.
Local Notation cleared := lin3e281_clear.cleared.
Definition exitTok (P:nat) (r:Z) (j:nat) (z:list lev) (wf:N->list lev) : Prop :=
 exists d ds row ss, dP d=P /\ shortPath d ds row ss r /\ child_size (d::ds)=j /\
  z=zoneT (d::ds) (row::ss) [] /\ forall a, wf a=zoneT (d::ds) (cleared (d::ds) (row::ss) r a) [].
Lemma tok_top d r rs x g gf :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 5<=P -> scanned d r rs -> lastPaid P r rs=x -> (4100<=g)%N -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (0<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z ->
 exitTok P r (S (Pnx P)) [lvOf P s] (fun a=>[lvOf P (empty_row d r s a)]).
Proof.
 intros P s U B <- F J R [A D].
 unfold P in J,R. rewrite (proj2 (proj2 B)) in J,R.
 assert (T:shortPath d [] s [] r).
 { split;[|exact (conj U (conj R D))]. exact (conj B (conj (conj eq_refl F) (conj J A))). }
 exists d,(@nil ldat),s,(@nil lst). split;[reflexivity|]. split;[exact T|]. split;[reflexivity|]. split;[reflexivity|].
 intro a. reflexivity.
Qed.
Lemma tok_transfer d r rs g gf j z wf :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 scanned d r rs -> (4100<=g)%N -> reserved d (lastPaid P r rs) g gf ->
 exitTok (Pnx P) (further P (lastPaid P r rs) g gf) j z wf ->
 exitTok P r j (lvOf P s::z) (fun a=>lvOf P (afterCarry P r rs g)::wf a).
Proof.
 intros P s S1 J Pay (f & ds & row & ss & D & S0 & Ej & Ez & Ew).
 assert (C:readyRow d r rs (sixGap P) g gf).
 { split;[exact S1|]. split;[exact (conj eq_refl J)|].
   rewrite <-(proj2 (proj2 S1)). exact (conj (proj1 Pay) (proj1 (proj2 Pay))). }
 destruct S1 as (B & F & L).
 assert (T:further P (lastPaid P r rs) g gf=forecast d r (brief s)).
 { unfold P,s. rewrite L. reflexivity. }
 assert (U:afterCarry P r rs g=empty_row d r s (coin d r s)).
 { unfold P,s,afterCarry. rewrite L. reflexivity. }
 exists d,(f::ds),s,(row::ss). split;[reflexivity|]. split.
 { rewrite T in S0. exact (conj C (conj D S0)). }
 split;[exact Ej|]. split;[rewrite Ez;reflexivity|].
 intro a. rewrite (Ew a),U,T. reflexivity.
Qed.
Lemma tok_four d r h G z t j wf (a:bool) (p y:nat) :
 RegA (dP d) -> h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 exitTok (Pnx (dP d)) (sentAt d r h G) j t wf ->
 exists s wf', routeActionsD (dP d) (rowIn d r) h 3 a p y z a p y s /\
   exitTok (dP d) (rowIn d r (h+3)) j s wf' /\
   forall x, emptySlots d r (h+4) (keptAt d r h) (wf' x) (wf x).
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (row_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (proj1 (price_position d r (h+3) M)) as LP.
 pose proof (max_width d (proj1 (proj1 Q))) as MW.
 pose proof (credited _ _ _ (proj1 Q)) as J0.
 unfold sentAt in V. rewrite <-LP in L,V.
 pose proof (return_reserve (dP d) (dM d) _ (feeAt d r h) R MW J0 (proj1 (proj2 L))) as Z1.
 assert (Dd:reserved d (lastPaid (dP d) (rowIn d r (h+3)) (rowList d r (h+3))) (feeAt d r h) (savedAt d r h G))
   by exact (conj L (conj B Z1)).
 pose proof (tok_transfer d _ _ _ _ j t wf Q C Dd V) as U.
 rewrite <-Z0 in U.
 exists s. eexists. split;[exact (proj2 (rows_still _ _ _ _ _ _ _ _ _ y W))|]. split;[exact U|].
 intro x. replace (h+4) with (S (h+3)) by lia.
 assert (O1:observed (dP d) (rowIn d r (h+3)) s
   (lvOf (dP d) (afterCarry (dP d) (rowIn d r (h+3)) (rowList d r (h+3)) (feeAt d r h))::wf x)).
 { rewrite Z0. eapply keeping;[reflexivity|exact (proj1 Q)]. }
 pose proof (route_stock d _ _ _ _ (wf x) Dd) as K.
 pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
 split;[exact I0|]. split;[|reflexivity].
 apply (row_clock _ _ _ _ _ I0). eexists. unfold afterCarry,keptAt. rewrite visible_row,<-LP. reflexivity.
Qed.
Lemma tok_one d r h z t j wf (a:bool) (p y:nat) :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 overRow d r h z t ->
 exitTok (Pnx (dP d)) (childClock d r h) j t wf ->
 exists s wf', routeActionsD (dP d) (rowIn d r) (thirdDate h) 3 a p y z a p y s /\
   exitTok (dP d) (rowIn d r (thirdDate h+3)) j s wf' /\
   forall x, overRow d r (S h) (wf' x) (wf x).
Proof.
 intros R F T V. unfold overRow in *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (tok_four d r (localDate (S h)) (rowGap d r h) z t j wf a p y R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (s & wf' & A & B & E).
 exists s,wf'. split;[exact A|]. split;[exact B|].
 intro x. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))). exact (E x).
Qed.
Lemma botU_moved (l:rowsT) u0 k : botU (moved l k) (u0+k)=botU l u0+cnt l k.
Proof.
 destruct l as [|[[d r] h] l'];[reflexivity|]. cbn [moved botU cnt]. unfold thirdDate. lia.
Qed.
Lemma botP_moved (l:rowsT) P0 k : botP (moved l k) P0=botP l P0.
Proof. destruct l as [|[[d r] h] l'];reflexivity. Qed.
Lemma botF_moved (l:rowsT) f0 k : botF (moved l k) f0=botF l f0.
Proof. destruct l as [|[[d r] h] l'];reflexivity. Qed.
Lemma cnt_moved (l:rowsT) k q : cnt (moved l k) q=cnt l q.
Proof. induction l as [|[[d r] h] l' IH];[reflexivity|]. cbn [moved cnt]. rewrite IH. reflexivity. Qed.
Lemma cnt_add (l:rowsT) k q : cnt l (k+q)=cnt l k+cnt l q.
Proof. rewrite !cnt_len. lia. Qed.
Lemma cnt_pos (l:rowsT) q : 1<=q -> 1<=cnt l q.
Proof. intro H. rewrite cnt_len. pose proof (Nat.pow_nonzero 4 (length l) ltac:(lia)). nia. Qed.
Lemma linked_moved (l:rowsT) P0 f0 u0 k q : linked l P0 f0 u0 (k+q) -> linked (moved l k) P0 f0 (u0+k) q.
Proof.
 induction l as [|[[d r] h] l' IH];[exact (fun x=>x)|].
 intros (RA & Pay & EP & Ein & Lk). cbn [moved linked].
 split;[exact RA|]. split.
 { intros i Hi. apply Pay. rewrite cnt_moved in Hi. rewrite cnt_add. lia. }
 split;[rewrite botP_moved;exact EP|]. split;[|exact (IH Lk)].
 intros i Hi. rewrite cnt_moved in Hi. rewrite botF_moved,botU_moved.
 replace (botU l' u0+cnt l' k+i) with (botU l' u0+(cnt l' k+i)) by lia.
 replace (h+cnt l' k+i) with (h+(cnt l' k+i)) by lia. apply Ein. rewrite cnt_add. lia.
Qed.
Lemma moved_moved (l:rowsT) k q : moved (moved l k) q=moved l (k+q).
Proof.
 induction l as [|[[d r] h] l' IH];[reflexivity|]. cbn [moved]. rewrite IH,cnt_moved,cnt_add. f_equal. f_equal. lia.
Qed.
Theorem tok_stack (l:rowsT) (a:bool) (p y:nat) : forall P0 f0 u0 j z t wf,
 linked l P0 f0 u0 1 -> stackOver l z t -> exitTok P0 (f0 u0) j t wf ->
 exists s wf', routeActionsD (botP l P0) (botF l f0) (botU l u0) (cnt l 1-1) a p y z a p y s /\
   exitTok (botP l P0) (botF l f0 (botU l u0+(cnt l 1-1))) j s wf' /\
   forall x, stackOver (moved l 1) (wf' x) (wf x).
Proof.
 induction l as [|[[d r] h] l' IH];intros P0 f0 u0 j z t wf Lk St V.
 - cbn [stackOver] in St. subst t. exists z,wf. cbn [botP botF botU cnt moved stackOver].
   split;[repeat split;reflexivity|]. split;[rewrite Nat.add_0_r;exact V|]. intro x. reflexivity.
 - destruct Lk as (RA & Pay & EP & Ein & Lk). destruct St as (y0 & O & St).
   destruct (IH P0 f0 u0 j y0 t wf Lk St V) as (s1 & wf1 & A1 & V1 & St1).
   pose proof (cnt_pos l' 1 (le_n _)) as C1. set (c1:=cnt l' 1-1) in *. assert (Ec:cnt l' 1=S c1) by (unfold c1;lia). clearbody c1.
   rewrite EP in A1,V1.
   pose proof (actions_shiftD _ _ (childClock d r) c1 _ h _ _ _ _ _ _ _ _
     (fun i Hi=>Ein i ltac:(lia)) A1) as A1'.
   destruct (route_chainD d r h c1 z y0 a p y a p y s1 RA (fun i Hi=>Pay i ltac:(lia)) O A1') as (w & A2 & O2).
   rewrite (Ein c1 ltac:(lia)) in V1.
   destruct (tok_one d r (h+c1) w s1 j wf1 a p y RA (fun i Hi=>Pay i ltac:(lia)) O2 V1) as (s & wf' & A3 & V3 & O3).
   exists s,wf'. cbn [botP botF botU cnt moved stackOver].
   replace (4*cnt l' 1-1) with (4*c1+3) by lia.
   split.
   { apply (lin3h12_route.actions_joinD _ _ (4*c1) _ 3 _ _ _ _ a p y w _ _ _ _ A2).
     replace (thirdDate h+4*c1) with (thirdDate (h+c1)) by (unfold thirdDate;lia). exact A3. }
   split.
   { replace (thirdDate h+(4*c1+3)) with (thirdDate (h+c1)+3) by (unfold thirdDate;lia). exact V3. }
   intro x. exists (wf1 x). split;[|exact (St1 x)].
   replace (h+cnt l' 1) with (S (h+c1)) by lia. exact (O3 x).
Qed.
