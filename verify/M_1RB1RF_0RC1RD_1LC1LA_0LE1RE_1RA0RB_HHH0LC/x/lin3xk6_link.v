(* lin3xk6_link (written by work/lin3xk6/gen_link.py): A LEANED HEAD ROW AND THE ROWS BEHIND IT AS ONE LINK; the leaned row is read by lin3x29_debris.row_restL *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e227_upper lin3e257_budget lin3e41_tow lin3e573_order lin3e594_prefix lin3e659_bound lin3e714_train lin3e716_iter lin3e717_paid lin3e725_tag lin3e727_six lin3e729_slots lin3e766_roll lin3e93_sweep lin3f10_guard lin3f27_fold lin3f27_link lin3h97_link lin3h97_row lin3h97_scan lin3i03_meter lin3i03_scan lin3i42_link lin3i42_low lin3i44_tape lin3r_rules lin3v11_tie lin3v11_tierows lin3v13_link lin3x92_scan.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
From L3 Require Import lin3v11_tie lin3v11_tierows lin3v13_link lin3x92_scan.
Local Open Scope nat_scope.
From L3 Require lin3e331_unit lin3xb7_link lin3xk6_cut lin3x29_debris lin3x11_rowm.
(* lin3xb7_link.linkOK with the runs of the rows replaced by any map B of tapes; ws only gives the sizes (a leaned row is no rowD: a dummy with its sizes stands for it) *)
Definition linkL mg P (f fl:gfront) lo hi (ws:list lin3f27_fold.rowD) (B:list run->list run) : Prop := forall q s,
 lo+2*length ws<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+Z.of_nat (length ws)) (liftP (length ws) P) fl q' e /\
  q<=q'+2*length ws /\ q'<=q+rowsGrow ws /\ q+rowsLowG ws<=q'+2*length ws /\
  forall T,den (B T) 0inf=obj (den T 0inf).
(* a leaned row at its last date m: saved gaps, the paid units of the dates S x .. m-1, the leaned slot of date x *)
Definition leanRow (d:ldat) (r:Z) (x m:nat) (T:list run) : list run :=
 trailRuns (passGaps d r m (savedCount d r (S x) (x/2) (m-S x))) (rearAfter d r (S x) (x/2) (m-S x) (lin3xk6_cut.leanTail d r x T)).
Definition leanShape (d:ldat) (r:Z) (x:nat) : Prop := exists A Y,
 lin3x29_debris.leanOK (dP d) A Y /\ lin3e105_skel.rN Y=3 /\ forall T,lin3xk6_cut.leanTail d r x T=lin3x29_debris.leanRear (dP d) A Y T.
Theorem lean_link mg d r x m f lo hi q s :
 let P:=dP d in
 lin3x11_rowm.rowGuardM mg d r (S x) (x/2) m f lo hi -> 129<=P -> leanShape d r x -> S x<m -> x/2<=S x/2 ->
 lo<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (FV,3) q' e /\
  q<=q'+2 /\ q'<=q+rowGrow d r (S x) m /\ q+(m-S x)*(P+3)<=q'+2 /\
  forall T,den (leanRow d r x m T) 0inf=obj (den T 0inf).
Proof.
 intros P G Big (A & Y & Dg & RY & Sh) Um Hh Q H. unfold lin3x11_rowm.rowGuardM,rowGrow,leanRow in *. cbv zeta in G. fold P in G|-*.
 destruct (m-S x) as [|a] eqn:Et;[exfalso;clear - Et Um;lia|]. clear Et.
 assert (Es:savedCount d r (S x) (S x/2) (S a)=savedCount d r (S x) (x/2) (S a)) by reflexivity.
 rewrite Es in *. clear Es.
 remember (savedCount d r (S x) (x/2) (S a)) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Lo & Hi).
 assert (Lo64:64<=q) by (unfold Pnx in Lo;lia).
 pose proof (lin3v13_scan.savedV_le d r (S x) (x/2) (S a) Gd) as Sv. rewrite <-Ec in Sv.
 destruct (gaps_G mg P f _ q s R0 L Tg Lo64 ltac:(rewrite Len;lia) ltac:(rewrite Len;exact Gk) H) as (e1 & E1 & M1).
 rewrite Len in M1.
 assert (Adj:gapAdjG f c<=1 /\ gapAdjG f c<=c) by (unfold gapAdjG;destruct c,(fst f);lia).
 pose proof (trainM_ok _ _ _ E1) as Run1.
 specialize (Nv ltac:(lia)). specialize (Ok ltac:(lia)).
 destruct (gapsG f c) as [fr b]. cbn [fst snd] in Nv. destruct Nv as [-> Nf].
 destruct (lin3x29_debris.row_restL mg d r (S x) (x/2) a A Y fr (q+c-gapAdjG f c) e1 R0 R0' Big Ok Gd Nf Dg
   ltac:(fold P;lia) ltac:(fold P;lia) M1) as (o2 & l2 & e & q' & Run & M & W1 & W2 & W3 & D).
 fold P in M,W1,W2,W3,D. rewrite <-Ec in W3. rewrite RY in M.
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run)|].
 split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,Sh,D. reflexivity.
Qed.
(* the leaned head row and the rows behind it as one link; w is any fields value *)
Theorem link_lean mg d r x m w f fl lo hi ws :
 lin3x11_rowm.rowGuardM mg d r (S x) (x/2) m f (lo+2*length ws) hi -> 129<=dP d -> leanShape d r x -> S x<m -> x/2<=S x/2 ->
 lin3xb7_link.linkOK (mg+1) (Pnx (dP d)) (FV,3) fl lo (hi+rowGrow d r (S x) m) ws ->
 linkL mg (dP d) f fl lo hi ((d,r,S x,m,w)::ws) (fun T=>leanRow d r x m (rowsRuns ws T)).
Proof.
 intros G Big Sh Um Hh Rest q s Q H. cbn [length] in Q.
 destruct (lean_link mg d r x m f _ hi q s G Big Sh Um Hh ltac:(lia) H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
 destruct (Rest q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
 exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [length liftP rowsGrow rowsRuns rowsLowG].
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (mg+Z.of_nat (S (length ws)))%Z with (mg+1+Z.of_nat (length ws))%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D1,D2. reflexivity.
Qed.
Theorem met_front_rowsN fl M m fr q d r u h mm v ws (B:list run->list run) lo hi (X:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in let sc:=savedCount d r u h (mm-u) in
 dP d=P -> u<mm -> h<=u/2+1 -> fr<>FV ->
 rowGuardV 9 d r u h mm v (fr,3) (lo+2*length ws+1) hi ->
 linkL 10 (Pnx P) (botG (FE,3) v) fl lo (hi+rowGrow d r u mm) ws B ->
 lo+2*length ws+1<=q<=hi ->
 metAt M m (frontS 9 P fr (q+sc)) (den (rearAfter d r u h (mm-u) (slotRuns (dP d) v (B X)))) src ->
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
