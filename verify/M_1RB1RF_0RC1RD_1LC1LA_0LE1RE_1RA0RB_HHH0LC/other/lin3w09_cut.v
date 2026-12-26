From BusyCoq Require TM.
From L3 Require lin3e318_three lin3i36_visit lin3i38_kept lin3w09_lean.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e570_row lin3e570_chain lin3e583_pass lin3e583_block lin3e664_prefix lin3e665_align lin3e672_lean lin3e674_lift lin3e675_zero lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_rear lin3e716_iter lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation overV := lin3i36_visit.overV.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation rapid := lin3e318_three.rapid.
Local Notation leanRoute := lin3w09_lean.leanRoute.
Definition routesTo d r h := (forall j,j<h -> routePaid d r j) /\ (routePaid d r h \/ leanRoute d r h).
Lemma routes_paid d r h : (forall j,j<=h -> routePaid d r j) -> routesTo d r h.
Proof. intro A. split;[intros j J;apply A;lia|left;exact (A h (le_n _))]. Qed.
Theorem over_visitsL A d r m M : RegA (dP d) -> thirdDate M<=m -> routesTo d r M ->
 visitsV (dP d) (rowIn d r) m A -> visitsV (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM [Pay Last] (F & Flat & Walk).
 apply lin3i36_visit.walking_visits;[exact (lin3i36_visit.flexible_over A d r F)|].
 intros R j t c v Tail Hj (z & O & Start) Run.
 assert (Step:exists s w,routeActions (dP d) (rowIn d r) (thirdDate j) 3 false 0 z false 0 s /\
   walks (dP d) (rowIn d r (thirdDate j+3)) s R w Tail /\ overRow d r (S j) w v).
 { destruct (Nat.eq_dec (S j) M) as [E|N].
   - subst M. destruct Last as [P|L].
     + refine (walking_parent d r j z R Tail t v Rg _ O Run). intros l Hl.
       destruct (Nat.eq_dec l (S j)) as [->|N];[exact P|exact (Pay l ltac:(lia))].
     + exact (lin3w09_lean.lean_parent d r j z R Tail t v Rg (fun l Hl=>Pay l ltac:(lia)) L O Run).
   - exact (walking_parent d r j z R Tail t v Rg (fun l Hl=>Pay l ltac:(lia)) O Run). }
 destruct Step as (s & w & Path & Step & O').
 pose proof (lin3i36_visit.third_add (S j) (M-S j)) as E2. replace (S j+(M-S j)) with M in E2 by lia.
 assert (E1:thirdDate (S j)=S (thirdDate j+3)) by (unfold thirdDate;lia).
 destruct (Flat R (thirdDate j) z c 3 false 0 s ltac:(lia) ltac:(lia) Start Path) as (mid & Move & Next).
 destruct (Walk R (thirdDate j+3) s mid w Tail ltac:(lia) Next Step) as (dst & Back & Done).
 exists dst. split;[exact (progress_trans _ _ _ _ Move Back)|].
 exists w. split;[exact O'|]. rewrite E1. exact Done.
Qed.
Inductive cutsL : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> list rowD -> Prop :=
| cl_nil P g h mA : h<=mA -> cutsL P g [] h h mA []
| cl_cons P g d r l h h1 m mA i q ws :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> routesTo d r h1 ->
   cutsL (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
   q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
   viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r (thirdDate h1+q) ->
   thirdDate h1+q<m -> m<=mA ->
   fitsRow d r (thirdDate h1+q) ((thirdDate h1+q)/2) -> forced d r (thirdDate h1+q) -> markedFrom d r (thirdDate h1+q) ->
   cutsL P g ((d,r)::l) h m mA ((d,r,thirdDate h1+q,m,lin3i38_kept.cutFields d r h1 q)::ws).
Theorem cascadeL l : forall P g h m mA ws A R t c,
 cutsL P g l h m mA ws -> visitsV P g mA A -> stackV A l R h t c ->
 exists T post dst,c -[tm]->* dst /\ A T m post dst /\
  runsZ P post T=rowsRuns ws (runsZ (lin3i38_kept.topP P l) t R).
Proof.
 induction l as [|[d r] l IH];intros P g h m mA ws A R t c C V S0.
 - inversion C;subst. cbn [lin3i36_visit.stackV] in S0. exists R,t,c. split;[constructor|]. split;[exact S0|reflexivity].
 - inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk];subst.
   cbn [lin3i36_visit.stackV] in S0.
   pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
   pose proof (over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
   destruct (IH _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
   destruct (lin3i38_kept.cut_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O1)
     as (T & post & dst & Run2 & End & Kp).
   exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 (progress_evstep _ _ _ Run2))|]. split;[exact End|].
   cbn [rowsRuns lin3i38_kept.topP]. rewrite <-W1.
   apply (lin3i38_kept.kept_word d r (thirdDate h1+q) m _ T post _ _ (Nat.lt_le_incl _ _ Hu) Kp).
   destruct (m-(thirdDate h1+q)) as [|j] eqn:Ej;[exfalso;lia|]. cbn [savedCount]. f_equal. lia.
Qed.
Theorem cascade_bottomL d r l P g h m mA ws A R t c :
 cutsL P g ((d,r)::l) h m mA ws -> visitsV P g mA A -> stackV A ((d,r)::l) R h t c ->
 exists u fv ws' T post dst,ws=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (lin3i38_kept.topP P ((d,r)::l)) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C V S0.
 inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk];subst.
 cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (cascadeL l _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (lin3i38_kept.cut_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O1)
   as (T & post & dst & Run2 & End & Kp).
 exists (thirdDate h1+q),(lin3i38_kept.cutFields d r h1 q),ws0,T,post,dst. split;[reflexivity|]. split;[exact Hu|].
 split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [lin3i38_kept.topP];rewrite <-W1;exact Kp|].
 split;[reflexivity|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
Qed.
