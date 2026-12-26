From BusyCoq Require TM.
From L3 Require lin3e11_inv lin3e257_budget lin3e318_three lin3e530_ledger lin3e566_stream lin3h93_rows lin3i36_visit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e34_tr lin3e39_inst lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e570_ready lin3e525_tick lin3e569_track lin3e570_row lin3e582_flow lin3e583_pass lin3e583_block lin3e594_prefix lin3e662_split lin3e664_solid lin3e664_prefix lin3e665_align lin3e666_tail lin3e674_clock lin3e675_zero lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_rear lin3e716_turn lin3e716_iter lin3e729_slots lin3f27_link lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn lin3e570_quiet.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation overV := lin3i36_visit.overV.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation fromV := lin3i36_visit.fromV.
Local Notation rapid := lin3e318_three.rapid.
Theorem present_kept d r u z R : present d r u z ->
 kept d r u (u/2) R z (slotRuns (dP d) (visible z) (runsZ (Pnx (dP d)) (List.tl z) R)).
Proof.
 intro Z0.
 destruct (ledger_shape _ _ _ _ _ _ (proj1 Z0)) as (G & a & b & t & E & _). subst z.
 assert (Y:intact d r u (u/2)).
 { destruct Z0 as (((rs & G0 & a0 & b0 & t0 & Eq & Solid & W & _) & _) & _).
   pose proof (f_equal (@visible) Eq) as B. rewrite !visible_row in B.
   inversion B as [[Len]]. unfold rowList,lin3e530_ledger.ledger in Len. rewrite length_map,length_seq in Len.
   change (u/2=length rs) in Len. unfold intact,saved. rewrite Len,<-W. exact Solid. }
 split;[exact Y|].
 pose proof (cut_runs d r u (u/2) G a b t R (le_n _)) as Cr. cbv zeta in Cr.
 rewrite (lin3h93_rows.remainder_at d r u (u/2) G a b t R (length (rowList d r u))) in Cr.
 unfold rowList in Cr. rewrite Cr. rewrite visible_row. cbn [List.tl runsZ lvOf runsA runsB].
 unfold remainderAt. rewrite skipn_all2;[reflexivity|].
 unfold passGaps,saved,lin3e530_ledger.ledger,lin3e11_inv.gapsOf. rewrite !length_map,length_seq. apply le_n.
Qed.
Theorem run_keptP A d r u m R z c B b t :
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) b A ->
 viable d r -> rapid d -> linedUp d ->
 (forall a,canKeep d r (u+a) (savedCount d r u m a)) ->
 A R u z c -> kept d r u m R z B -> u+S t<=b ->
 exists T post dst,c -[tm]->+ dst /\ A T (u+S t) post dst /\
 kept d r (u+S t) (wideMarker d r (u+t)) T post (rearAfter d r u m (S t) B).
Proof.
 intros Flex Walk V Rap L Next H Old E.
 destruct (run_kept A d r u m R z c B b t Flex Walk V Rap L Next H Old ltac:(lia)) as (T & w & y & Run & At & I).
 destruct (Next t) as (M & J & F & D & P).
 destruct (turn_kept _ _ _ _ _ _ _ V Rap L P I M J F D) as (Y & pre & T1 & post & Eq & Act & End).
 rewrite Nat.add_succ_r in E |- *.
 destruct (Walk Y _ _ _ _ _ E (Flex _ _ _ _ _ _ At Eq) Act) as (dst & U & Done).
 exists T1,post,dst. split;[|exact (conj Done End)].
 exact (evstep_progress_trans _ _ _ _ Run U).
Qed.
Lemma kept_word d r u m sc T post v X :
 u<=m -> kept d r m sc T post (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) v X)) ->
 sc=savedCount d r u (u/2) (m-u) -> runsZ (dP d) post T=rowRuns d r u m v X.
Proof.
 intros L [_ E] S. rewrite E. apply lin3h93_rows.full_rowsE;[reflexivity|lia|exact S].
Qed.
Theorem cut_loopK A d r i g m u R z c :
 visitsV (dP d) g m A -> (forall v,u<=v<m -> g v=rowIn d r v) ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r u -> u<m ->
 fitsRow d r u (u/2) -> forced d r u -> markedFrom d r u ->
 A R u z c -> present d r u z ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) (visible z) (runsZ (Pnx (dP d)) (List.tl z) R))).
Proof.
 intros V Eg Vi L Ra Li Du Hm Fit Fo Mk Start Z0.
 destruct (lin3i36_visit.visits_from _ _ _ _ _ u Eg V) as (F & _ & Walk).
 pose proof (keep_later d r u (u/2) i Vi L Ra Du (Nat.Div0.div_le_upper_bound u 2 u ltac:(clear;lia)) Fit Fo Mk) as Next.
 remember (m-u-1) as t eqn:Et. assert (Em:m=u+S t) by lia. subst m.
 destruct (run_keptP (fromV A u) d r u (u/2) R z c _ (u+S t) t F Walk Vi Ra Li Next (conj (le_n _) Start)
   (present_kept d r u z R Z0) (le_n _)) as (T & post & dst & Run & [_ End] & Kp).
 exists T,post,dst. split;[exact Run|]. split;[exact End|].
 replace (u+S t-1) with (u+t) by lia. replace (u+S t-u) with (S t) by lia. exact Kp.
Qed.
Fixpoint riseAt d r (v:lin3e257_budget.fields) (h q:nat) : lin3e257_budget.fields :=
 match q with 0 => v | S j => riseAt d r (lin3e257_budget.localNext d (rowIn d r h) v) (S h) j end.
Definition cutFields d r h q : lin3e257_budget.fields :=
 riseAt d r (thirdDate h/2,lin3e566_stream.rowGap d r h,None,None) (thirdDate h) q.
Lemma risesK d r h G z q a p :
 q<=3 -> (forall u,h<=u<h+q -> rowFund d r u) ->
 present d r h z -> visible z=(h/2,G,None,None) ->
 exists w,routeActions (dP d) (rowIn d r) h q a p z a p w /\ present d r (h+q) w /\ List.tl w=List.tl z /\
  visible w=riseAt d r (h/2,G,None,None) h q.
Proof.
 intros Hq F A E.
 destruct q as [|q].
 { exists z. rewrite Nat.add_0_r. split;[repeat split;reflexivity|exact (conj A (conj eq_refl E))]. }
 destruct (row_quiet _ _ _ _ (F h ltac:(lia)) A ltac:(rewrite E;discriminate)) as (w & W & B & T & J).
 rewrite E in J.
 destruct q as [|q].
 { exists w. replace (h+1) with (S h) by lia. split;[|exact (conj B (conj T J))].
   exists a,p,w. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ W))|repeat split;reflexivity]. }
 destruct (row_quiet _ _ _ _ (F (S h) ltac:(lia)) B ltac:(rewrite J;discriminate)) as (v & V & C & U & K).
 rewrite J in K.
 destruct q as [|q].
 { exists v. replace (h+2) with (S (S h)) by lia. split;[|split;[exact C|split;[rewrite U;exact T|exact K]]].
   exists a,p,w. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ W))|].
   exists a,p,v. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ V))|repeat split;reflexivity]. }
 destruct (row_quiet _ _ _ _ (F (S (S h)) ltac:(lia)) C ltac:(rewrite K;discriminate)) as (y & Y & D & X & L).
 rewrite K in L.
 assert (q=0) by lia. subst q.
 exists y. replace (h+3) with (S (S (S h))) by lia. split;[|split;[exact D|split;[rewrite X,U;exact T|exact L]]].
 exists a,p,w. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ W))|].
 exists a,p,v. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ V))|].
 exists a,p,y. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ Y))|repeat split;reflexivity].
Qed.
Theorem cut_rowK A d r i m h q R t c :
 let u:=thirdDate h+q in
 visitsV (dP d) (rowIn d r) m A ->
 q<=3 -> (forall v,thirdDate h<=v<u -> rowFund d r v) ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r u -> u<m ->
 fitsRow d r u (u/2) -> forced d r u -> markedFrom d r u ->
 overV A d r R h t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) (cutFields d r h q) (runsZ (Pnx (dP d)) t R))).
Proof.
 intros u V Hq Fu Vi L Ra Li Du Hm Fit Fo Mk (z & O & Start).
 destruct O as (Pz & Ez & Et).
 destruct (risesK d r (thirdDate h) _ z q false 0 Hq Fu Pz Ez) as (w & Act & Pw & Tw & Vw).
 fold u in Act,Pw.
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R u w c1).
 { destruct q as [|q].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|].
     unfold u. rewrite Nat.add_0_r. exact Start.
   - destruct (proj1 (proj2 V) R (thirdDate h) z c (S q) false 0 w ltac:(fold u;lia) ltac:(lia) Start Act) as (c1 & Run & Next).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Next]. }
 destruct Mid as (c1 & Run1 & Start1).
 destruct (cut_loopK A d r i (rowIn d r) m u R w c1 V (fun v _=>eq_refl) Vi L Ra Li Du Hm Fit Fo Mk Start1 Pw)
   as (T & post & dst & Run2 & End & Kp).
 exists T,post,dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 rewrite Vw,Tw,Et in Kp. exact Kp.
Qed.
Fixpoint topP (P:nat) (l:list (ldat*Z)) : nat :=
 match l with [] => P | (d,r)::l' => topP (Pnx (dP d)) l' end.
Inductive cutsK : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> list rowD -> Prop :=
| ck_nil P g h mA : h<=mA -> cutsK P g [] h h mA []
| ck_cons P g d r l h h1 m mA i q ws :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> (forall j,j<=h1 -> routePaid d r j) ->
   cutsK (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
   q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
   viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r (thirdDate h1+q) ->
   thirdDate h1+q<m -> m<=mA ->
   fitsRow d r (thirdDate h1+q) ((thirdDate h1+q)/2) -> forced d r (thirdDate h1+q) -> markedFrom d r (thirdDate h1+q) ->
   cutsK P g ((d,r)::l) h m mA ((d,r,thirdDate h1+q,m,cutFields d r h1 q)::ws).
Theorem cascadeK l : forall P g h m mA ws A R t c,
 cutsK P g l h m mA ws -> visitsV P g mA A -> stackV A l R h t c ->
 exists T post dst,c -[tm]->* dst /\ A T m post dst /\
  runsZ P post T=rowsRuns ws (runsZ (topP P l) t R).
Proof.
 induction l as [|[d r] l IH];intros P g h m mA ws A R t c C V S0.
 - inversion C;subst. cbn [lin3i36_visit.stackV] in S0. exists R,t,c. split;[constructor|]. split;[exact S0|reflexivity].
 - inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk];subst.
   cbn [lin3i36_visit.stackV] in S0.
   pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
   pose proof (lin3i36_visit.over_visits A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
   destruct (IH _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
   destruct (cut_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O1)
     as (T & post & dst & Run2 & End & Kp).
   exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 (progress_evstep _ _ _ Run2))|]. split;[exact End|].
   cbn [rowsRuns topP]. rewrite <-W1.
   apply (kept_word d r (thirdDate h1+q) m _ T post _ _ (Nat.lt_le_incl _ _ Hu) Kp).
   destruct (m-(thirdDate h1+q)) as [|j] eqn:Ej;[exfalso;lia|]. cbn [savedCount]. f_equal. lia.
Qed.
Theorem cascade_bottomK d r l P g h m mA ws A R t c :
 cutsK P g ((d,r)::l) h m mA ws -> visitsV P g mA A -> stackV A ((d,r)::l) R h t c ->
 exists u fv ws' T post dst,ws=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (topP P ((d,r)::l)) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C V S0.
 inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk];subst.
 cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3i36_visit.over_visits A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (cascadeK l _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (cut_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O1)
   as (T & post & dst & Run2 & End & Kp).
 exists (thirdDate h1+q),(cutFields d r h1 q),ws0,T,post,dst. split;[reflexivity|]. split;[exact Hu|].
 split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [topP];rewrite <-W1;exact Kp|].
 split;[reflexivity|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
Qed.
Lemma rear_last d r u h m B :
 u<m -> putRear d r m (wideMarker d r (m-1)) (rearAfter d r u h (m-u) B)=rearAfter d r u h (S m-u) B.
Proof.
 intro L. replace (S m-u) with (S (m-u)) by lia. remember (m-u) as j eqn:E. destruct j as [|j];[exfalso;lia|].
 change (rearAfter d r u h (S (S j)) B) with (putRear d r (u+S j) (savedCount d r u h (S j)) (rearAfter d r u h (S j) B)).
 cbn [savedCount]. replace (u+S j) with m by lia. replace (u+j) with (m-1) by lia. reflexivity.
Qed.
Lemma keep_last d r u h m :
 u<m -> (forall a,canKeep d r (u+a) (savedCount d r u h a)) -> canKeep d r m (wideMarker d r (m-1)).
Proof.
 intros L N. pose proof (N (m-u)) as X. remember (m-u) as j eqn:E. destruct j as [|j];[exfalso;lia|].
 cbn [savedCount] in X. replace (u+S j) with m in X by lia. replace (u+j) with (m-1) in X by lia. exact X.
Qed.
