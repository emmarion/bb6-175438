From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_int lin3e123_tg lin3e17_val lin3e20_zone lin3e223_place lin3e227_upper lin3e331_unit lin3e35_hcr lin3e38_sz lin3e41_tow lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e707_train lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e718_object lin3e725_tag lin3e727_object lin3e727_six lin3e729_slots lin3e93_sweep lin3f26_generic lin3f27_fold lin3f27_link lin3f56_lean lin3h97_link lin3i03_meter lin3i42_link lin3i42_low lin3i44_tape lin3r_rules lin3v11_tierows lin3v13_link lin3x92_front.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e38_sz lin3e41_tow lin3e105_skel lin3e111_int lin3e123_tg lin3e223_place lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e659_bound lin3e707_train lin3e714_train lin3e716_rear lin3e717_paid lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3e727_object lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e105_skel lin3e729_slots lin3f27_link lin3f27_fold lin3h97_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_train lin3e718_object lin3i42_link lin3i42_low lin3i03_meter lin3i44_tape.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
From L3 Require Import lin3v11_tierows lin3v13_link.
Local Open Scope nat_scope.
Local Notation frontC := lin3x92_front.frontC.
Local Notation funding := lin3e727_six.funding.
Local Notation endBounds := lin3e717_paid.endBounds.
Lemma start_six_c r f P q b s :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P -> funding r f P q b s ->
 exists a,vmk s (sixGap P)=Some a /\ funding r f P (S q) 2 a.
Proof.
 intros R0 L Q F.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price P L). lia. }
 destruct (scale_marker r P (lin3e727_six.initialK f) (lin3e727_six.initialH f) q b s _ ltac:(lia) L Q (lin3e727_six.activeK f) F G)
   as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. exists a. exact (conj E V).
Qed.
Lemma whole_train_c r f P q b s :
 (1<=r)%Z -> 128<=P -> 64<=q -> q+P+1<=limit P -> funding r f P q b s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ funding r f P (q+P+1) 2 d.
Proof.
 intros R0 L Q U H. destruct (start_six_c r f P q b s R0 L ltac:(lia) H) as (a & E & D).
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 exact (scale_six r P (lin3e727_six.initialK f) (lin3e727_six.initialH f) P ltac:(lia) L (lin3e727_six.activeK f)
    (le_n _) (S q) a ltac:(lia) ltac:(lia) D).
Qed.
Lemma paid_zero d r mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 (1<=mg)%Z -> 128<=P -> wideMarker d r u=0 -> 0<m -> pricesFit d r u m ->
 64<=q -> q+P+4+m<=limit P ->
 (tollL P<=x)%Z -> endBounds P (q+P+1) (Z.to_N (x-tollL P)) ->
 funding mg f P q b s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+3+m) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros P x R L H0 M0 G Q V Cost E A.
 destruct (lin3f26_generic.row_remaining d r u m 0 G) as [Len T].
 set (hs:=skipn 0 (passGaps d r u m)) in *.
 destruct (whole_train_c mg f P q b s R L Q ltac:(lia) A) as (a & Tr & Fa).
 destruct (lin3e727_object.close_unit mg f P (q+P+1) a s ([sixGap P]++dtsN P) _ hs R L ltac:(lia) ltac:(lia) ltac:(lia) T Tr Fa E)
   as (u' & e & O & Rr & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (trainM_ok _ _ _ Rr)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+m) with (q+P+1+2+length hs) by lia. exact Me.
 - intro B. unfold putRear. rewrite H0. fold x. apply Z.leb_le in Cost. fold P. rewrite Cost.
   unfold paidRear,remainderAt. fold hs. fold P. fold x.
   rewrite (view_unit [sixGap P] P _ (trailRuns hs B) ltac:(lia)),trailRuns_den,markers. reflexivity.
Qed.
Lemma zero_fee d r u0 u y :
 let P:=dP d in let x:=valueAt d r u 0 in
 plainRow d r -> lin3f56_lean.clearOK d r u0 -> u0<=u -> 0<u -> y<=limit P ->
 wideMarker d r u=0 -> (tollL P<=x)%Z -> (x-tollL P<=64*p4 P)%Z ->
 endBounds P y (Z.to_N (x-tollL P)).
Proof.
 intros P x A Cl U U0 Y H0 T B.
 pose proof (Cl u y U Y) as D. cbv zeta in D. rewrite H0 in D. fold P x in D. pose proof (lin3e123_tg.BQ_ge y).
 pose proof (proj1 A) as V. pose proof (proj1 (proj2 V)) as L. pose proof (proj1 (proj2 A)) as P4.
 apply lin3e717_paid.end_form.
 - lia.
 - pose proof (plain_digit d r u 0 A U0) as E. fold x in E.
   fold P in P4. change (lin3e38_sz.RegSz P) in L.
   pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (F:(tollL P mod 4=0)%Z) by (unfold tollL;rewrite (lin3e38_sz.UK_R P L);lia). lia.
Qed.
Theorem met_front_rows0 M m fr q d r u h mm1 v ws lo hi (X:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in let z:=savedCount d r u h (mm1-u) in let x:=valueAt d r mm1 0 in
 dP d=P -> u<mm1 -> h<=u/2+1 -> fr<>FV ->
 wideMarker d r mm1=0 -> 0<z -> pricesFit d r mm1 z ->
 (tollL P<=x)%Z -> endBounds P (q+P+1) (Z.to_N (x-tollL P)) -> 64<=q ->
 rowGuardV 9 d r u h mm1 v (FE,3) (lo+2*length ws+1) hi ->
 rowsOKG2 10 (Pnx P) (botG (FE,3) v) lo (hi+rowGrow d r u mm1) ws ->
 lo+2*length ws+1<=q+P+3<=hi ->
 metAt M m (fun s=>exists c,frontC 9 P fr q c s) (den (rearAfter d r u h (S mm1-u) (slotRuns (dP d) v (rowsRuns ws X)))) src ->
 exists dst q',src -[tm]->* dst /\ q+P+3<=q'+2*length ws+1 /\ q'<=q+P+3+rowsGrow ((d,r,u,mm1,v)::ws) /\
  q+P+3+rowsLowG ((d,r,u,mm1,v)::ws)<=q'+2*length ws+1 /\
  atGM M m (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontG2 (botG (FE,3) v) ws) q' X dst.
Proof.
 intros P z x Ed Um Hh Nf H0 Z0 Pf Cost Eb Q64 G Rest Q Fm.
 pose proof G as (_ & _ & L & _ & _ & _ & _ & _ & _ & _ & Hi). rewrite Ed in L,Hi.
 set (q0:=q+P+3) in *.
 set (Qe:=fun e:sst=>exists q2,q0<=q2+2*length ws+1 /\ q2<=q0+rowsGrow ((d,r,u,mm1,v)::ws) /\
   q0+rowsLowG ((d,r,u,mm1,v)::ws)<=q2+2*length ws+1 /\
   stateG (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontG2 (botG (FE,3) v) ws) q2 e).
 match type of Fm with metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,(exists c,frontC 9 P fr q c s) -> exists ob len e,StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s (c & F).
   set (fb:=match fr with F1=>true | _=>false end).
   assert (F0:funding 9 fb (dP d) q c s).
   { rewrite Ed. unfold fb,frontC,funding in *. destruct fr;[exact F|exact F|congruence]. }
   assert (Ez:S mm1-u=S (mm1-u)) by lia.
   assert (Lz:q+dP d+4+z<=limit (dP d)).
   { assert (Sz:savedCount d r u (u/2) (mm1-u)=z) by (unfold z;destruct (mm1-u);[lia|reflexivity]).
     pose proof Hi as Hi'. unfold lin3f27_link.rowGrow in Hi'. rewrite Sz in Hi'. rewrite Ed in Hi'|-*. unfold q0 in Q. clear - Hi' Q. clearbody P z. revert Hi'. generalize ((mm1-u)*(P+3)) (u/2). intros. lia. }
   destruct (paid_zero d r 9 fb mm1 z q c s ltac:(lia) ltac:(rewrite Ed;exact L) H0 Z0 Pf Q64 Lz
     ltac:(rewrite Ed;exact Cost) ltac:(rewrite Ed;exact Eb) F0) as (o0 & l0 & e0 & Run0 & M0 & D0).
   assert (F':frontS 9 (dP d) FE (q0+z) e0).
   { unfold q0. rewrite <-Ed. replace (q+dP d+3+z) with (q+dP d+3+z) in M0 by reflexivity.
     unfold frontS,funding in *. replace (q+dP d+3+z) with (q+dP d+3+z) by reflexivity. exact M0. }
   destruct (row_afterV_lo 9 d r u h mm1 v FE _ hi q0 e0 G Um Hh Q ltac:(discriminate) F') as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
   rewrite Ed in M1.
   destruct (rows_linkG2_lo ws 10%Z (Pnx P) _ lo (hi+rowGrow d r u mm1) q1 e1 Rest ltac:(lia) M1)
     as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
   pose proof (StepM_trans _ _ _ _ _ _ _ Run0 (StepM_trans _ _ _ _ _ _ _ Run1 Run2)) as Run.
   do 2 eexists. exists e2. split;[exact Run|]. split.
   - exists q2. split;[lia|]. split;[cbn [rowsGrow];lia|]. split;[cbn [rowsLowG];lia|]. exact M2.
   - cbv beta. rewrite Ez. cbn [rearAfter]. replace (u+(mm1-u)) with mm1 by lia. fold z.
     rewrite D0,D1,D2. reflexivity. }
 destruct (met_step M m _ Qe _ (den X) src St Fm) as (dst & Run & (e & W & G0 & t & (q2 & B1 & B2 & B3 & Fe) & Rp & Ec & Mt)).
 exists dst,q2. split;[exact Run|]. split;[exact B1|]. split;[exact B2|]. split;[exact B3|].
 exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
