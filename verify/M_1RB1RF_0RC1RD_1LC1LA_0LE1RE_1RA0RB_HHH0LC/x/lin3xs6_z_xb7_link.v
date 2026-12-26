(* lin3xs6_z_xb7_link: lin3xb7_link WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xb7_link. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e227_upper lin3e257_budget lin3e41_tow lin3e573_order lin3e594_prefix lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e717_paid lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e729_slots lin3e766_roll lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3h97_row lin3h97_scan lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3r_rules lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_scan lin3xs6_z_x92_scan.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_scan lin3xs6_z_x92_scan.
From L3 Require Import lin3xb7_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Open Scope nat_scope.
Definition linkOK mg P (f fl:gfront) lo hi (ws:list lin3f27_fold.rowD) : Prop := forall q s,
 lo+2*length ws<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+Z.of_nat (length ws)) (liftP (length ws) P) fl q' e /\
  q<=q'+2*length ws /\ q'<=q+rowsGrow ws /\ q+rowsLowG ws<=q'+2*length ws /\
  forall T,den (rowsRuns ws T) 0inf=obj (den T 0inf).
Theorem link_rows mg P f lo hi ws : rowsOKG2 mg P f lo hi ws -> linkOK mg P f (rowsFrontG2 f ws) lo hi ws.
Proof. intros G q s Q H. exact (rows_linkG2_lo ws mg P f lo hi q s G Q H). Qed.
Definition rowGuardZ mg d r u m1 (v:lin3e257_budget.fields) (f:gfront) lo hi :=
 let P:=dP d in let t:=m1-u in let h:=u/2 in let z:=savedCount d r u h t in let x:=valueAt d r m1 0 in
 rOK mg /\ rOK (mg+1) /\ 128<=P /\ u<m1 /\ lin3h97_row.rowOK d r u /\
 lin3h97_scan.guardsW d r u h t /\ pricesFit d r m1 z /\ 0<z /\
 wideMarker d r m1=0 /\ (tollL P<=x)%Z /\ (forall y,y<=limit P -> endBounds P y (Z.to_N (x-tollL P))) /\
 snd f=3 /\ fst f<>FV /\ botOKG2 P (FE,3) v /\
 Z.to_nat (mg-536870912)+(Pnx P+39)<=lo /\ hi+rowGrow d r u (S m1)+3<=limit P.
Theorem row_linkZ mg d r u m1 v f lo hi q s :
 let P:=dP d in
 rowGuardZ mg d r u m1 v f lo hi -> lo<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG2 (FE,3) v) q' e /\
  q<=q'+2 /\ q'<=q+rowGrow d r u (S m1) /\ q+(S m1-u)*(P+3)<=q'+2 /\
  forall T,den (rowRuns d r u (S m1) v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Q H. assert (U0:u<m1) by exact (proj1 (proj2 (proj2 (proj2 G)))).
 unfold rowGuardZ,rowGrow,rowRuns,afterPasses in *. cbv zeta in G. fold P in G|-*.
 assert (E1:S m1-u=S (m1-u)) by (clear - U0;lia). rewrite E1 in G|-*. clear E1.
 remember (m1-u) as t eqn:Et. assert (Eu:u+t=m1) by (clear - U0 Et;lia).
 remember (savedCount d r u (u/2) t) as z eqn:Ez.
 destruct G as (R0 & R0' & L & U & Ok & Gd & Pf & Z0 & W0 & Cost & Eb & Fb & Nf & Bg & Lo & Hi).
 assert (S0:savedCount d r u (u/2) (S t)=0) by (cbn [savedCount];rewrite Eu;exact W0).
 rewrite S0 in Hi|-*.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 pose proof (lin3h97_scan.savedW_le d r u (u/2) t Gd) as Sv. rewrite <-Ez in Sv.
 destruct f as [fr b]. cbn [fst snd] in Fb,Nf. subst b.
 set (fb:=match fr with F1=>true | _=>false end).
 assert (M0:funding mg fb P q 3 s).
 { unfold fb,stateG in *. cbn [fst snd] in H. destruct fr;[exact H|exact H|congruence]. }
 assert (Q64:64<=q) by (unfold Pnx in Lo;lia).
 rewrite Nat.mul_succ_l in Hi|-*.
 destruct (paid_zero d r mg fb m1 z q 3 s R1 L W0 Z0 Pf Q64 ltac:(fold P;lia) Cost (Eb (q+P+1) ltac:(fold P;lia)) M0)
  as (o1 & l1 & e1 & Run1 & M1 & D1). fold P in M1.
 destruct (lin3xs6_z_i03_scan.rewind_c d r u Ok mg u (u/2) t R1 (le_n u) Gd false (q+P+3+z) e1 ltac:(lia)
   ltac:(fold P;rewrite <-Ez;lia) M1) as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz. rewrite <-Ez in Sz.
 assert (M2':stateG mg P (FE,3) y e2) by (destruct t;exact M2).
 destruct (bottom_linkG2 mg P (FE,3) v y e2 R0 R0' L Bg ltac:(destruct t;lia) ltac:(destruct t;lia) M2')
   as (o & l & e & q' & Run & M & B1 & B2 & D).
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (StepM_trans _ _ _ _ _ _ _ Run2 Run))|].
 split;[exact M|]. split;[destruct t;lia|]. split;[destruct t;lia|]. split;[destruct t;lia|].
 intro T. change (passGaps d r (S m1) 0) with (@nil N). cbn [trailRuns rearAfter]. rewrite Eu,<-Ez,D1,D2,D. reflexivity.
Qed.
Theorem link_zero mg d r u m1 v f fl lo hi ws :
 rowGuardZ mg d r u m1 v f (lo+2*length ws) hi ->
 linkOK (mg+1) (Pnx (dP d)) (botG2 (FE,3) v) fl lo (hi+rowGrow d r u (S m1)) ws ->
 linkOK mg (dP d) f fl lo hi ((d,r,u,S m1,v)::ws).
Proof.
 intros G Rest q s Q H. cbn [length] in Q.
 destruct (row_linkZ mg d r u m1 v f _ hi q s G ltac:(lia) H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
 destruct (Rest q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
 exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [length liftP rowsGrow rowsRuns rowsLowG].
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (mg+Z.of_nat (S (length ws)))%Z with (mg+1+Z.of_nat (length ws))%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D1,D2. reflexivity.
Qed.
Theorem met_front_rowsK fl M m fr q d r u h mm v ws lo hi (X:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in let sc:=savedCount d r u h (mm-u) in
 dP d=P -> u<mm -> h<=u/2+1 -> fr<>FV ->
 rowGuardV 9 d r u h mm v (fr,3) (lo+2*length ws+1) hi ->
 linkOK 10 (Pnx P) (botG (FE,3) v) fl lo (hi+rowGrow d r u mm) ws ->
 lo+2*length ws+1<=q<=hi ->
 metAt M m (frontS 9 P fr (q+sc)) (den (rearAfter d r u h (mm-u) (slotRuns (dP d) v (rowsRuns ws X)))) src ->
 exists dst q',src -[tm]->* dst /\ q<=q'+2*length ws+1 /\ q'<=q+rowsGrow ((d,r,u,mm,v)::ws) /\
  q+rowsLowG ((d,r,u,mm,v)::ws)<=q'+2*length ws+1 /\
  atGM M m (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) fl q' X dst.
Proof.
 intros P sc Ed Um Hh Nf G Rest Q Fm.
 set (Qe:=fun e:sst=>exists q2,q<=q2+2*length ws+1 /\ q2<=q+rowsGrow ((d,r,u,mm,v)::ws) /\
   q+rowsLowG ((d,r,u,mm,v)::ws)<=q2+2*length ws+1 /\
   stateG (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) fl q2 e).
 match type of Fm with metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,frontS 9 P fr (q+sc) s -> exists ob len e,StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   assert (F':frontS 9 (dP d) fr (q+sc) s) by (rewrite Ed;exact F).
   destruct (row_afterV_lo 9 d r u h mm v fr _ hi q s G Um Hh Q Nf F') as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
   rewrite Ed in M1.
   destruct (Rest q1 e1 ltac:(lia) M1)
     as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
   pose proof (StepM_trans _ _ _ _ _ _ _ Run1 Run2) as Run.
   do 2 eexists. exists e2. split;[exact Run|]. split.
   - exists q2. split;[lia|]. split;[cbn [rowsGrow];lia|]. split;[cbn [rowsLowG];lia|]. exact M2.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (met_step M m _ Qe _ (den X) src St Fm) as (dst & Run & (e & W & G0 & t & (q2 & B1 & B2 & B3 & Fe) & Rp & Ec & Mt)).
 exists dst,q2. split;[exact Run|]. split;[exact B1|]. split;[exact B2|]. split;[exact B3|].
 exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
