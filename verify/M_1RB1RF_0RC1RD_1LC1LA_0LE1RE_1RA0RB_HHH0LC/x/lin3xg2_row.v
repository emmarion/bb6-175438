(* lin3xg2_row: one row of the line stack as a FACT (rowPass), lists of rows (rowsPass), the two known kinds (cut, tied), the lowest row (bottom_cut) *)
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
From L3 Require lin3xf2_cut lin3x17_row lin3ex6u_c_h50_bridge lin3ex6u_c_i37_row lin3i37_row lin3e579_class lin3e579_speed lin3e227_upper lin3e570_row.
(* INTERFACE, tape side, one row.  rowPass: whatever visits the row's caller A allows up to date m, a row standing at index h1 with word (t,R) reaches A at date m,
   and the word it leaves is the ledger word of (u, m, fv).  HOW the row gets there (cut, tied, ..) is not visible above this line. *)
Definition rowPass (d:ldat) (r:Z) (h1 u m:nat) fv : Prop := forall A R t c,
 visitsV (dP d) (rowIn d r) m A -> overV A d r R h1 t c ->
 exists T post dst,c -[tm]->* dst /\ A T m post dst /\ runsZ (dP d) post T=rowRuns d r u m fv (runsZ (Pnx (dP d)) t R).
(* the same for a list of rows, lowest first *)
Definition rowsPass (P:nat) (g:nat->Z) (l:list (ldat*Z)) (h m mA:nat) (ws:list rowD) : Prop := forall A R t c,
 visitsV P g mA A -> stackV A l R h t c ->
 exists T post dst,c -[tm]->* dst /\ A T m post dst /\ runsZ P post T=rowsRuns ws (runsZ (topP P l) t R).
(* the row's own clock: which call reaches index h1 of the row above *)
Definition rowGate (d:ldat) (r:Z) (h1:nat) : Prop := RegA (dP d) /\ routesTo d r h1.
Theorem rows_nil P g h mA : rowsPass P g [] h h mA [].
Proof. intros A R t c _ S0. exists R,t,c. split;[constructor|]. split;[exact S0|reflexivity]. Qed.
Theorem rows_cons P g d r l h h1 u m mA fv ws :
 P=dP d -> (forall v,v<mA -> g v=rowIn d r v) -> rowGate d r h1 -> thirdDate h1<=m -> m<=mA ->
 rowPass d r h1 u m fv -> rowsPass (Pnx (dP d)) (childClock d r) l h h1 h1 ws -> rowsPass P g ((d,r)::l) h m mA ((d,r,u,m,fv)::ws).
Proof.
 intros -> Eg [Rg Pay] Hu Hm RP Up A R t c V S0. cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg (Nat.le_trans _ _ _ Hu Hm) Pay V1) as V2.
 destruct (Up _ _ _ _ V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (RP A T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) O1) as (T & post & dst & Run2 & End & W).
 exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 cbn [rowsRuns lin3i38_kept.topP]. rewrite <-W1. exact W.
Qed.
(* KIND 1: a cut row (date u<m).  Also what the LOWEST row must be (bottom_cut). *)
Definition cutFit (d:ldat) (r:Z) (i h1 q m:nat) : Prop := let u:=thirdDate h1+q in
 (q<=3 /\ (forall v,thirdDate h1<=v<u -> rowFund d r v)) /\ (viable d r /\ dlam d=lamT i /\ rapid d /\ linedUp d /\ durable d r u) /\
 u<m /\ (fitsRow d r u (u/2) /\ forced d r u /\ markedFrom d r u).
Theorem pass_cut d r i h1 q m : cutFit d r i h1 q m -> rowPass d r h1 (thirdDate h1+q) m (cutFields d r h1 q).
Proof.
 intros ((Hq & Fu) & (Vi & L & Ra & Li & Du) & Hu & Fit & Fo & Mk) A R t c V O.
 destruct (lin3i38_kept.cut_rowK A d r i m h1 q R t c V Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O) as (T & post & dst & Run2 & End & Kp).
 exists T,post,dst. split;[exact (progress_evstep _ _ _ Run2)|]. split;[exact End|].
 apply (lin3i38_kept.kept_word d r (thirdDate h1+q) m _ T post _ _ (Nat.lt_le_incl _ _ Hu) Kp).
 destruct (m-(thirdDate h1+q)) as [|j] eqn:Ej;[exfalso;lia|]. cbn [savedCount]. f_equal. lia.
Qed.
(* KIND 2: a tied row (date = m).  No toll. *)
Theorem pass_tie d r h1 q : q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
 rowPass d r h1 (thirdDate h1+q) (thirdDate h1+q) (cutFields d r h1 q).
Proof. intros Hq Fu A R t c V O. exact (lin3xf2_cut.tie_rowK A d r h1 q R t c V Hq Fu O). Qed.
(* the lowest row is a cut row: its last call is still to come *)
Theorem bottom_cut d r i l P g h h1 q m ws A R t c :
 P=dP d -> (forall v,v<m -> g v=rowIn d r v) -> rowGate d r h1 -> cutFit d r i h1 q m -> rowsPass (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
 visitsV P g m A -> stackV A ((d,r)::l) R h t c ->
 let u:=thirdDate h1+q in exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) (cutFields d r h1 q) (rowsRuns ws (runsZ (topP P ((d,r)::l)) t R)))) /\
  (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros -> Eg [Rg Pay] ((Hq & Fu) & (Vi & L & Ra & Li & Du) & Hu & Fit & Fo & Mk) Up V S0 u. cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r m h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (Up _ _ _ _ V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (lin3i38_kept.cut_rowK A d r i m h1 q T1 post1 c1 V1 Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O1) as (T & post & dst & Run2 & End & Kp).
 exists T,post,dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [lin3i38_kept.topP];rewrite <-W1;exact Kp|].
 exact (keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
Qed.
(* the three from a proved row rectangle (used at every row) *)
Section Rect.
Variables (d:ldat) (r W:Z) (x:nat->Z) (h1 q:nat).
Hypothesis R : lin3x17_row.rowRect d W x (8+4*h1+q) (5+2*h1).
Hypothesis E : x 0%nat=r.
Lemma gate_rect : rowGate d r h1.
Proof.
 subst r. split;[exact (proj1 (proj2 R))|]. apply lin3w09_cut.routes_paid. intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W x _ _ R j);clear - Hj;lia.
Qed.
Lemma fund_rect : q<=3 -> forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v.
Proof.
 subst r. intros Hq v Hv. unfold thirdDate in Hv. apply (lin3ex6u_c_h50_bridge.rect_fund d W x _ _ R v);[clear - Hv;lia|].
 assert (Hv':v<=4*h1+11) by (clear - Hv Hq;lia). apply (Nat.le_trans _ ((4*h1+11)/2));[apply Nat.Div0.div_le_mono;exact Hv'|].
 replace (4*h1+11) with (1+(2*h1+5)*2) by (clear;lia). rewrite Nat.div_add by (clear;lia). change (1/2) with 0. clear. lia.
Qed.
Theorem fit_rect i m : q<=3 -> dlam d=lamT i -> rapid d -> linedUp d -> lin3e579_class.compatible d ->
 S (dh d)<=lin3e579_speed.speed i*((thirdDate h1+q)-(thirdDate h1+q)/2) -> (lin3e227_upper.tollL (dP d)<=rowPrice d r (thirdDate h1+q))%Z ->
 thirdDate h1+q<m -> cutFit d r i h1 q m.
Proof.
 intros Hq L Ra Li Co Age T Hu. pose proof (fund_rect Hq) as Fu. subst r. pose proof (lin3ex6u_c_i37_row.rect_viable d W x _ _ R) as V.
 pose proof (lin3i37_row.marked_age d (x 0%nat) _ i (proj1 V) Co L Age) as M. destruct (lin3i37_row.turn_atoms d (x 0%nat) _ i V Ra L Li M T) as (F & Fo & Du & _).
 exact (conj (conj Hq Fu) (conj (conj V (conj L (conj Ra (conj Li Du)))) (conj Hu (conj F (conj Fo M))))).
Qed.
End Rect.
