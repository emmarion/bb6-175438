From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e17_val lin3e20_zone lin3e223_place lin3e35_hcr lin3e41_tow lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e716_iter lin3e718_object lin3e727_six lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_fold lin3f27_link lin3h97_link lin3h97_row lin3i03_meter lin3i42_link lin3i42_low lin3i44_tape lin3r_rules lin3v11_tierows lin3v13_scan lin3v13_slot lin3x11_debris lin3x11_rowm.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e41_tow lin3e51_sweepv lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e223_place lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e718_object lin3e716_iter lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e105_skel lin3f10_guard lin3f23_read lin3e707_cost lin3f27_link lin3f27_fold lin3e714_step lin3h97_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
From L3 Require Import lin3e714_train lin3e718_object lin3i42_link lin3i42_low lin3i03_meter lin3i44_tape.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
From L3 Require Import lin3v11_tierows lin3v13_slot lin3v13_scan lin3x11_debris lin3x11_rowm.
Definition leanRear P (A Y:N) (T:list run) : list run :=
 trailRuns [lin3e525_tick.sixGap P;A;lin3e525_tick.sixGap (P-1)] (runsA (P-1) (Some Y) T).
Definition leanOK P (A Y:N) : Prop :=
 lin3e105_skel.rN A=3 /\ (Z.of_N A<=64*p4 (Pnx P))%Z /\ (p4 P<=Z.of_N Y<=64*p4 (Pnx P))%Z.
Lemma six_low P : 128<=P -> (p4 P<=Z.of_N (lin3e525_tick.sixGap P)<=64*p4 P)%Z.
Proof.
 intro L. unfold lin3e525_tick.sixGap. split;[|exact (proj2 (lin3e707_train.six_bound P P (le_n _)))].
 rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E. pose proof (big_price P L). lia.
Qed.
Lemma six_pred P : 128<=P -> (p4 P<=Z.of_N (lin3e525_tick.sixGap (P-1)))%Z.
Proof.
 intro L. unfold lin3e525_tick.sixGap. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L (P-1)) as E. rewrite <-p4_eq in E. replace (S (P-1)) with P in E by lia. pose proof (big_price P L). lia.
Qed.
Theorem bottom_lean mg P (fr:front) A Y q s :
 rOK mg -> rOK (mg+1) -> 129<=P -> leanOK P A Y -> Pnx P+36<=q -> q+3*P+12<=limit P ->
 (fr=FE /\ stateG mg P (FE,3) q s \/ fr=FV /\ stateG mg P (FV,3) (S q) s) ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (FV,lin3e105_skel.rN Y) (q+P+5) e /\
  forall T,den (leanRear P A Y T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L (Ar & Ab & Yb) Q Lim H. set (C:=Pnx P) in *.
 assert (I:129<=C) by (unfold C,Pnx;lia).
 pose proof (big_price C ltac:(lia)) as X1.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply p4_mono;unfold C,Pnx;lia).
 assert (Cost:forall j,j<=P+3 -> (BQ (q+j)<=p4 P)%Z) by (intros j J;apply small_cost;[lia|unfold limit in Lim;lia]).
 pose proof (Cost 0 ltac:(lia)) as S0. rewrite Nat.add_0_r in S0. pose proof (Cost 1 ltac:(lia)) as S1. pose proof (Cost 2 ltac:(lia)) as S2.
 pose proof (Cost (P+2) ltac:(lia)) as S3. clear Cost. rewrite Nat.add_1_r in S1. replace (q+2) with (S (S q)) in S2 by lia.
 pose proof (six_low P ltac:(lia)) as G.
 assert (Mk:exists a,vmk s (lin3e525_tick.sixGap P)=Some a /\ margin (mg+1) (p4 C) KE 1 (S q) 2 a).
 { destruct H as [[_ H]|[_ H]];unfold stateG in H;cbn [fst snd fK sH] in H.
   - pose proof (lift_any mg (p4 P) C KE 1 q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     destruct (bank_marker (mg+1) (p4 C) KE 1 q 3 s (lin3e525_tick.sixGap P) R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & E & V).
     unfold lin3e525_tick.sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     destruct (rejoin_any (mg+1) (p4 C) 1 (S q) s (lin3e525_tick.sixGap P) R X1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)) as (a & E & V).
     unfold lin3e525_tick.sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E1 & H1).
 destruct (bank_marker (mg+1) (p4 C) KE 1 (S q) 2 a A R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];apply N2Z.is_nonneg) Ab) as (b & E2 & H2).
 rewrite Ar in H2.
 destruct (bank_marker (mg+1) (p4 C) KE 1 (S (S q)) 3 b (lin3e525_tick.sixGap (P-1)) R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H2
   ltac:(cbn [mkGc];pose proof (six_pred P ltac:(lia));lia)
   ltac:(pose proof (proj2 (six_low (P-1) ltac:(lia)));pose proof (p4_mono (P-1) P ltac:(lia));lia)) as (c & E3 & H3).
 unfold lin3e525_tick.sixGap in H3. rewrite lin3e111_int.six_res in H3.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 destruct (scale_six (mg+1) C KE 1 (P-1) R ltac:(lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (S (S (S q))) c ltac:(lia) ltac:(lia) H3) as (d & E4 & H4).
 replace (S (S (S q))+(P-1)) with (q+(P+2)) in H4 by lia.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(P+2)) d Y KV 1 (3+(q+(P+2)))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) H4 ltac:(lia) ltac:(lia) eq_refl) as (e & O & F).
 assert (O':vobj s (OA ([lin3e525_tick.sixGap P;A;lin3e525_tick.sixGap (P-1)]++dtsN (P-1)) Y)=Some e).
 { cbn [vobj app vtrain]. rewrite E1,E2,E3,E4. exact O. }
 do 2 eexists. exists e. split;[exact (fullM_motion _ _ _ _ O')|]. split.
 - unfold stateG. cbn [fst snd fK sH]. replace (q+P+5) with (3+(q+(P+2))) by lia. exact F.
 - intro T. exact (view_unit _ (P-1) Y T ltac:(lia)).
Qed.
Lemma row_restL mg d r u h a A Y fr qa s :
 let P:=dP d in
 rOK mg -> rOK (mg+1) -> 129<=P -> lin3h97_row.rowOK d r u -> guardsV d r u h (S a) -> fr<>FV -> leanOK P A Y ->
 Pnx P+36<=qa -> qa+S a*(P+3)+h+3*P+12<=limit P ->
 stateG mg P (fr,3) qa s ->
 exists obj len e q',StepM s obj len e /\ stateG (mg+1) (Pnx P) (FV,lin3e105_skel.rN Y) q' e /\
  qa<=q'+1 /\ q'<=qa+S a*(P+3)+h+3*P+9 /\ qa+S a*(P+3)<=q'+1+savedCount d r u h (S a) /\
  forall T,den (rearAfter d r u h (S a) (leanRear P A Y T)) 0inf=obj (den T 0inf).
Proof.
 intros P R0 R0' L Ok Gd Nf Dg Lo Hi H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 pose proof (savedV_le d r u h (S a) Gd) as Sv.
 set (fb:=match fr with F1=>true | _=>false end).
 assert (M1':funding mg fb P qa 3 s).
 { unfold fb,stateG in *. cbn [fst snd] in H. destruct fr;[exact H|exact H|congruence]. }
 destruct (rewind_v d r u Ok mg u h (S a) R1 (le_n u) Gd fb qa s ltac:(unfold Pnx in Lo;lia)
   ltac:(fold P;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz.
 assert (Bot:exists o l e,StepM e2 o l e /\ stateG (mg+1) (Pnx P) (FV,lin3e105_skel.rN Y) (y+P+5) e /\
   forall T,den (leanRear P A Y T) 0inf=o (den T 0inf)).
 { destruct ((match a with 0=>negb fb | S _=>true end) && tightAt d r u h)%bool;cbn [endF] in M2.
   - exact (bottom_lean mg P FV A Y y e2 R0 R0' L Dg ltac:(lia) ltac:(lia) (or_intror (conj eq_refl M2))).
   - exact (bottom_lean mg P FE A Y y e2 R0 R0' L Dg ltac:(lia) ltac:(lia) (or_introl (conj eq_refl M2))). }
 destruct Bot as (o & l & e & Run & M & D).
 do 3 eexists. exists (y+P+5).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
Theorem row_afterL mg d r u h m A Y fr lo hi q s :
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rowGuardM mg d r u h m (fr,3) lo hi -> 129<=P -> leanOK P A Y -> u<m -> h<=u/2+1 -> lo<=q<=hi -> fr<>FV ->
 frontS mg P fr (q+c) s ->
 exists obj len e q',StepM s obj len e /\ stateG (mg+1) (Pnx P) (FV,lin3e105_skel.rN Y) q' e /\
  q<=q'+1 /\ q'<=q+rowGrow d r u m /\ q+(m-u)*(P+3)<=q'+1 /\
  forall T,den (rearAfter d r u h t (leanRear P A Y T)) 0inf=obj (den T 0inf).
Proof.
 intros P t0 c0 G Big Dg Um Hh Q Nf H. unfold rowGuardM,rowGrow in *. cbv zeta in G. fold P in G|-*.
 subst c0. subst t0.
 destruct (m-u) as [|a] eqn:Et;[lia|].
 assert (Es:savedCount d r u (u/2) (S a)=savedCount d r u h (S a)) by reflexivity.
 rewrite Es in *.
 remember (savedCount d r u h (S a)) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & _ & _ & _ & Lo & Hi).
 destruct (row_restL mg d r u h a A Y fr (q+c) s R0 R0' Big (Ok ltac:(lia)) Gd Nf Dg
   ltac:(fold P;lia) ltac:(fold P;lia) H)
   as (o2 & l2 & e & q' & Run & M & W1 & W2 & W3 & D). fold P in M,W1,W2,W3,D. rewrite <-Ec in W3.
 exists o2,l2,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
Qed.
Theorem met_front_rowsL M m fr q d r u h mm A Y ws lo hi (X:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in let sc:=savedCount d r u h (mm-u) in let f:=(FV,lin3e105_skel.rN Y) in
 dP d=P -> 129<=P -> u<mm -> h<=u/2+1 -> fr<>FV ->
 rowGuardM 9 d r u h mm (fr,3) (lo+2*length ws+1) hi -> leanOK P A Y ->
 rowsOKG2 10 (Pnx P) f lo (hi+rowGrow d r u mm) ws ->
 lo+2*length ws+1<=q<=hi ->
 metAt M m (frontS 9 P fr (q+sc)) (den (rearAfter d r u h (mm-u) (leanRear P A Y (rowsRuns ws X)))) src ->
 exists dst q',src -[tm]->* dst /\ q<=q'+2*length ws+1 /\ q'<=q+rowGrow d r u mm+rowsGrow ws /\
  q+(mm-u)*(P+3)+rowsLowG ws<=q'+2*length ws+1 /\
  atGM M m (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontG2 f ws) q' X dst.
Proof.
 intros P sc f Ed Big Um Hh Nf G Dg Rest Q Fm.
 set (Qe:=fun e:sst=>exists q2,q<=q2+2*length ws+1 /\ q2<=q+rowGrow d r u mm+rowsGrow ws /\
   q+(mm-u)*(P+3)+rowsLowG ws<=q2+2*length ws+1 /\
   stateG (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontG2 f ws) q2 e).
 match type of Fm with metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,frontS 9 P fr (q+sc) s -> exists ob len e,StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   assert (F':frontS 9 (dP d) fr (q+sc) s) by (rewrite Ed;exact F).
   destruct (row_afterL 9 d r u h mm A Y fr _ hi q s G ltac:(rewrite Ed;exact Big) ltac:(rewrite Ed;exact Dg) Um Hh Q Nf F') as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
   rewrite Ed in M1,V1,D1.
   destruct (rows_linkG2_lo ws 10%Z (Pnx P) _ lo (hi+rowGrow d r u mm) q1 e1 Rest ltac:(lia) M1)
     as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
   pose proof (StepM_trans _ _ _ _ _ _ _ Run1 Run2) as Run.
   do 2 eexists. exists e2. split;[exact Run|]. split.
   - exists q2. split;[lia|]. split;[lia|]. split;[lia|]. exact M2.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (met_step M m _ Qe _ (den X) src St Fm) as (dst & Run & (e & W & G0 & t & (q2 & B1 & B2 & B3 & Fe) & Rp & Ec & Mt)).
 exists dst,q2. split;[exact Run|]. split;[exact B1|]. split;[exact B2|]. split;[exact B3|].
 exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
