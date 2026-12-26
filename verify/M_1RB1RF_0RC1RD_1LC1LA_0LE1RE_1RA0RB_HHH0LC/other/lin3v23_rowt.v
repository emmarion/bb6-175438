From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e257_budget lin3e331_unit lin3e39_sz lin3e41_tow lin3e525_tick lin3e714_train lin3e716_iter lin3e722_place lin3e723_intro lin3e725_tag lin3e729_slots lin3e766_roll lin3e93_sweep lin3f10_guard lin3f27_fold lin3f27_link lin3f31_ten lin3f54_fee lin3f55_rows lin3f79_base lin3i06_rear lin3i24_link lin3v23_word lin3w07_rowp.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e331_unit lin3e525_tick lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e716_iter lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e39_sz lin3e723_intro lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_train lin3e725_tag lin3e729_slots lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e331_unit lin3f10_guard lin3e716_iter lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e725_tag lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e257_budget lin3e729_slots lin3f27_link lin3f27_fold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link lin3f27_fold lin3f31_ten lin3f54_fee lin3f55_rows.
Local Open Scope nat_scope.
Definition wordSlot P (v:lin3e257_budget.fields) : Prop :=
 exists nn G g,v=(nn,G,None,Some g) /\ lin3e722_place.priceA P G /\ lin3e723_intro.priceB P g /\
  lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P g=3.
Definition tieSlot P a (v:lin3e257_budget.fields) : Prop :=
 (a=F1 /\ P mod 4=0 /\ wordSlot P v) \/ (a=F1 /\ P mod 4=0 /\ lin3w07_rowp.pairSlot P v) \/
 (a=FE /\ lin3w07_rowp.pairSlot P v).
Definition botFront4 fr (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in
 match a,b with None,Some _=>match fr with F1=>FV | _=>F1 end | _,_=>botFront fr v end.
Definition rowFront4 d r u m v fr := botFront4 (midFront fr (savedCount d r u (u/2) (m-u)) (m-u)) v.
Definition rowGuardT mg d r u m (v:lin3e257_budget.fields) fr lo hi :=
 let P:=dP d in let c:=savedCount d r u (u/2) 0 in
 m=u /\ rOK mg /\ rOK (mg+2) /\ 128<=P /\ pricesFit d r u c /\ tieSlot P (afterGaps fr c) v /\
 64<=lo /\ Pnx P+37<=lo+c /\ hi+(c+u/2+3*P+10)+3<=limit P.
Theorem row_link_tie mg d r u m v fr lo hi q s :
 let P:=dP d in
 rowGuardT mg d r u m v fr lo hi -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (rowFront4 d r u m v fr) q' e /\
  q<=q'<=q+rowGrow d r u m /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Q H. unfold rowGuardT in G. cbv zeta in G. fold P in G.
 destruct G as (-> & R0 & R2 & L & [Len Tg] & TS & Lo & Mid & Hi).
 unfold rowGrow,rowFront4,rowRuns,afterPasses. rewrite Nat.sub_diag. cbn [midFront rearAfter]. fold P.
 remember (savedCount d r u (u/2) 0) as c eqn:Ec.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (R1':rOK (mg+1)) by (unfold rOK in *;lia).
 destruct (gaps_front mg P fr _ q s R1 L Tg ltac:(lia) ltac:(rewrite Len;lia) H) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 assert (X0:(0<=p4 (Pnx P))%Z) by (apply lin3f27_link.p4_nonneg).
 assert (Mm:(1<=mg+1<=mg+2)%Z) by lia.
 destruct TS as [(Ea & D4 & (nn & G0 & g0 & -> & Pa & Pb & Ch & Rb))|[(Ea & D4 & (nn & y0 & g0 & -> & Bg))|(Ea & (nn & y0 & g0 & -> & Bg))]];
  rewrite Ea in M1|-*.
 - destruct (lin3v23_word.word_alone1 mg P G0 g0 (q+c-gapAdj fr c) e1 R0 R1' L D4 Pa Pb Ch Rb ltac:(lia) ltac:(lia) M1)
     as (o & l & e & Run & M & D).
   do 3 eexists. exists (q+c-gapAdj fr c+2*P+8).
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run)|].
   split;[exact (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ Mm X0 M)|]. split;[lia|].
   intro T. rewrite trailRuns_den,markers.
   change (slotRuns P (nn,G0,None,Some g0) T) with (trailRuns [G0] (runsB P (Some g0) T)).
   rewrite D. reflexivity.
 - destruct (lin3v23_word.pair_one1 mg P y0 g0 (q+c-gapAdj fr c) e1 R0 R1' L D4 Bg ltac:(lia) ltac:(lia) M1)
     as (o & l & e & Run & M & D).
   do 3 eexists. exists (q+c-gapAdj fr c+3*P+9).
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run)|].
   split;[exact (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ Mm X0 M)|]. split;[lia|].
   intro T. rewrite trailRuns_den,markers.
   change (slotRuns P (nn,sixGap P,Some y0,Some g0) T) with (trailRuns [sixGap P] (runsA P (Some y0) (runsB P (Some g0) T))).
   rewrite D. reflexivity.
 - destruct (lin3i24_link.pair_plain mg P y0 g0 (q+c-gapAdj fr c) e1 R0 L Bg ltac:(lia) ltac:(lia) M1)
     as (o & l & e & Run & M & D).
   do 3 eexists. exists (q+c-gapAdj fr c+3*P+7).
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run)|].
   split;[exact (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ Mm X0 M)|]. split;[lia|].
   intro T. rewrite trailRuns_den,markers.
   change (slotRuns P (nn,sixGap P,Some y0,Some g0) T) with (trailRuns [sixGap P] (runsA P (Some y0) (runsB P (Some g0) T))).
   rewrite D. reflexivity.
Qed.
Lemma front4_three mg d r u m v fr lo hi :
 lin3w07_rowp.rowGuard3 mg d r u m v fr lo hi -> rowFront4 d r u m v fr=rowFront d r u m v fr.
Proof.
 unfold rowFront4,rowFront. intros [G|G].
 - unfold rowGuard2 in G. cbv zeta in G. destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & Bg & _).
   remember (midFront fr (savedCount d r u (u/2) (m-u)) (m-u)) as a eqn:Ea. clear Ea.
   destruct v as [[[n G0] [y|]] [g|]];try reflexivity.
   unfold botGuard2,botGuard1,botGuard in Bg. destruct Bg as (-> & _). reflexivity.
 - unfold lin3w07_rowp.rowGuardP in G. cbv zeta in G.
   destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (nn & y & g & -> & _) & _). reflexivity.
Qed.
Definition rowGuard4 mg d r u m (v:lin3e257_budget.fields) fr lo hi :=
 lin3w07_rowp.rowGuard3 mg d r u m v fr lo hi \/ rowGuardT mg d r u m v fr lo hi.
Theorem row_link4 mg d r u m v fr lo hi q s :
 let P:=dP d in
 rowGuard4 mg d r u m v fr lo hi -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (rowFront4 d r u m v fr) q' e /\
  q<=q'<=q+rowGrow d r u m /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P [G|G] Q H.
 - rewrite (front4_three mg d r u m v fr lo hi G).
   exact (lin3w07_rowp.row_link3 mg d r u m v fr lo hi q s G Q H).
 - exact (row_link_tie mg d r u m v fr lo hi q s G Q H).
Qed.
Fixpoint rowsOK4 mg P fr lo hi (ws:list rowD) : Prop :=
 match ws with
 | []=>True
 | (d,r,u,m,v)::ws'=>dP d=P /\ rowGuard4 mg d r u m v fr lo hi /\
    rowsOK4 (mg+botMg v)%Z (Pnx P) (rowFront4 d r u m v fr) lo (hi+rowGrow d r u m) ws'
 end.
Fixpoint rowsFront4 fr (ws:list rowD) :=
 match ws with []=>fr | (d,r,u,m,v)::ws'=>rowsFront4 (rowFront4 d r u m v fr) ws' end.
Theorem rows_link4 ws : forall mg P fr lo hi q s,
 rowsOK4 mg P fr lo hi ws -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (rowsMg mg ws) (liftP (length ws) P) (rowsFront4 fr ws) q' e /\
  q<=q'<=q+rowsGrow ws /\
  forall T,den (rowsRuns ws T) 0inf=obj (den T 0inf).
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros mg P fr lo hi q s G Q H.
 - exists (fun x:side=>x),0,s,q. cbn [rowsMg length liftP rowsFront4 rowsGrow rowsRuns].
   split;[exact (lin3f79_base.vtrainC_okL _ _ _ (eq_refl:vtrain s []=Some s))|]. split;[exact H|]. split;[lia|]. intro T. reflexivity.
 - cbn [rowsOK4] in G. destruct G as (EP & G & Rest). subst P.
   destruct (row_link4 mg d r u m v fr lo hi q s G Q H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & D1).
   destruct (IH _ _ _ _ _ q1 e1 Rest ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & D2).
   exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [rowsMg length liftP rowsFront4 rowsGrow rowsRuns].
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[lia|].
   intro T. rewrite D1,D2. reflexivity.
Qed.
Lemma rows_rOK4 ws : forall mg P fr lo hi,rowsOK4 mg P fr lo hi ws -> rOK mg -> rOK (rowsMg mg ws).
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros mg P fr lo hi G R;cbn [rowsMg];[exact R|].
 cbn [rowsOK4] in G. destruct G as (_ & G & Rest).
 apply (IH _ _ _ _ _ Rest).
 assert (R2:rOK (mg+2)) by (destruct G as [[(_ & R2 & _)|(_ & R2 & _)]|(_ & _ & R2 & _)];exact R2).
 pose proof (botMg_bound v). unfold rOK in *. lia.
Qed.
Definition rowsLink4 mg P fr lo hi (ws:list rowD) fo : Prop :=
 (rOK mg -> rOK (rowsMg mg ws)) /\
 forall q s,lo<=q<=hi -> frontAt mg P fr q s ->
  exists obj len e q',lin3f79_base.StepOKL s obj len e /\
   frontAt (rowsMg mg ws) (liftP (length ws) P) fo q' e /\
   q<=q'<=q+rowsGrow ws /\
   forall T,den (rowsRuns ws T) 0inf=obj (den T 0inf).
Lemma rows_link_of4 ws mg P fr lo hi : rowsOK4 mg P fr lo hi ws -> rowsLink4 mg P fr lo hi ws (rowsFront4 fr ws).
Proof.
 intro G. split;[exact (rows_rOK4 ws mg P fr lo hi G)|].
 intros q s Q H. exact (rows_link4 ws mg P fr lo hi q s G Q H).
Qed.
