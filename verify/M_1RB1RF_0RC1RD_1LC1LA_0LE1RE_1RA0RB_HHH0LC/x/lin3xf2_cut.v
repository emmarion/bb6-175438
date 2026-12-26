From BusyCoq Require TM.
From L3 Require lin3e257_budget lin3e318_three lin3e566_stream lin3i36_visit lin3i38_kept lin3w09_lean lin3w09_cut.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e570_row lin3e570_chain lin3e583_pass lin3e583_block lin3e664_prefix lin3e665_align lin3e672_lean lin3e674_lift lin3e675_zero lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3f27_link lin3e716_rear lin3e716_iter lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation overV := lin3i36_visit.overV.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation rapid := lin3e318_three.rapid.
Local Notation routesTo := lin3w09_cut.routesTo.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation topP := lin3i38_kept.topP.
(* a row that the stop finds exactly at its deadline: no paid visit *)
Theorem tie_rowK A d r h q R t c :
 let u:=thirdDate h+q in
 visitsV (dP d) (rowIn d r) u A ->
 q<=3 -> (forall v,thirdDate h<=v<u -> rowFund d r v) ->
 overV A d r R h t c ->
 exists T post dst,c -[tm]->* dst /\ A T u post dst /\
  runsZ (dP d) post T=rowRuns d r u u (cutFields d r h q) (runsZ (Pnx (dP d)) t R).
Proof.
 intros u V Hq Fu (z & O & Start).
 destruct O as (Pz & Ez & Et).
 destruct (lin3i38_kept.risesK d r (thirdDate h) _ z q false 0 Hq Fu Pz Ez) as (w & Act & Pw & Tw & Vw).
 fold u in Act,Pw.
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R u w c1).
 { destruct q as [|q].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|].
     unfold u. rewrite Nat.add_0_r. exact Start.
   - destruct (proj1 (proj2 V) R (thirdDate h) z c (S q) false 0 w ltac:(fold u;lia) ltac:(lia) Start Act) as (c1 & Run & Next).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Next]. }
 destruct Mid as (c1 & Run1 & Start1).
 exists R,w,c1. split;[exact Run1|]. split;[exact Start1|].
 pose proof (lin3i38_kept.present_kept d r u w R Pw) as Kp. rewrite Vw,Tw,Et in Kp.
 apply (lin3i38_kept.kept_word d r u u (u/2) R w _ _ (le_n _)).
 - rewrite Nat.sub_diag. exact Kp.
 - rewrite Nat.sub_diag. reflexivity.
Qed.
(* cut rows and tied rows in any order *)
Inductive cutsM : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> list rowD -> Prop :=
| cm_nil P g h mA : h<=mA -> cutsM P g [] h h mA []
| cm_cons P g d r l h h1 m mA i q ws :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> routesTo d r h1 ->
   cutsM (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
   q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
   viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r (thirdDate h1+q) ->
   thirdDate h1+q<m -> m<=mA ->
   fitsRow d r (thirdDate h1+q) ((thirdDate h1+q)/2) -> forced d r (thirdDate h1+q) -> markedFrom d r (thirdDate h1+q) ->
   cutsM P g ((d,r)::l) h m mA ((d,r,thirdDate h1+q,m,cutFields d r h1 q)::ws)
| cm_tie P g d r l h h1 m mA q ws :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> routesTo d r h1 ->
   cutsM (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
   q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
   thirdDate h1+q=m -> m<=mA ->
   cutsM P g ((d,r)::l) h m mA ((d,r,m,m,cutFields d r h1 q)::ws).
Lemma cuts_keep P g l h m mA ws : lin3w09_cut.cutsL P g l h m mA ws -> cutsM P g l h m mA ws.
Proof. intro C. induction C;[apply cm_nil;assumption|eapply cm_cons;eassumption]. Qed.
Theorem cascadeM l : forall P g h m mA ws A R t c,
 cutsM P g l h m mA ws -> visitsV P g mA A -> stackV A l R h t c ->
 exists T post dst,c -[tm]->* dst /\ A T m post dst /\
  runsZ P post T=rowsRuns ws (runsZ (topP P l) t R).
Proof.
 induction l as [|[d r] l IH];intros P g h m mA ws A R t c C V S0.
 - inversion C;subst. cbn [lin3i36_visit.stackV] in S0. exists R,t,c. split;[constructor|]. split;[exact S0|reflexivity].
 - inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk
     |P0 g0 d0 r0 l0 h0 h1 m0 mA0 q ws0 EP Eg Rg Pay C' Hq Fu Hu Hm];subst.
   + cbn [lin3i36_visit.stackV] in S0.
     pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
     pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
     destruct (IH _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
     destruct (lin3i38_kept.cut_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O1)
       as (T & post & dst & Run2 & End & Kp).
     exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 (progress_evstep _ _ _ Run2))|]. split;[exact End|].
     cbn [rowsRuns lin3i38_kept.topP]. rewrite <-W1.
     apply (lin3i38_kept.kept_word d r (thirdDate h1+q) m _ T post _ _ (Nat.lt_le_incl _ _ Hu) Kp).
     destruct (m-(thirdDate h1+q)) as [|j] eqn:Ej;[exfalso;lia|]. cbn [savedCount]. f_equal. lia.
   + cbn [lin3i36_visit.stackV] in S0.
     pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
     pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
     destruct (IH _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
     destruct (tie_rowK A d r h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu O1)
       as (T & post & dst & Run2 & End & Kp).
     exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
     cbn [rowsRuns lin3i38_kept.topP]. rewrite <-W1. exact Kp.
Qed.
Definition lowCut (ws:list rowD) : Prop := match ws with [] => True | (_,_,u,m,_)::_ => u<m end.
(* the bottom row still makes its cut: its date is under its deadline *)
Theorem cascade_bottomM d r l P g h m mA ws A R t c :
 cutsM P g ((d,r)::l) h m mA ws -> lowCut ws ->
 visitsV P g mA A -> stackV A ((d,r)::l) R h t c ->
 exists u fv ws' T post dst,ws=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (topP P ((d,r)::l)) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C Low V S0.
 inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk
   |P0 g0 d0 r0 l0 h0 h1 m0 mA0 q ws0 EP Eg Rg Pay C' Hq Fu Hu Hm];subst.
 2:{ exfalso. exact (Nat.lt_irrefl _ Low). }
 cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (cascadeM l _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (lin3i38_kept.cut_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O1)
   as (T & post & dst & Run2 & End & Kp).
 exists (thirdDate h1+q),(cutFields d r h1 q),ws0,T,post,dst. split;[reflexivity|]. split;[exact Hu|].
 split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [lin3i38_kept.topP];rewrite <-W1;exact Kp|].
 split;[reflexivity|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
Qed.
