(* lin3xs6_z_xd0_debris: lin3xd0_debris WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xd0_debris. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3e105_skel lin3e111_marg lin3e123_tg lin3e131_foldw lin3e136_foldv lin3e17_ret lin3e20_zone lin3e223_place lin3e35_hcr lin3e39_sz lin3e41_tow lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e723_intro lin3e727_six lin3xs6_z_e727_six lin3e735_full lin3xs6_z_e735_full lin3e77_real lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_bottom lin3f23_read lin3xs6_z_f23_read lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3h97_row lin3i03_meter lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3m2_ahalf lin3r_rules lin3v07_zero lin3xs6_z_v07_zero lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_scan lin3xs6_z_v13_scan lin3v13_slot lin3xs6_z_v13_slot lin3x11_debris lin3xs6_z_x11_debris lin3x11_rowm lin3xs6_z_x11_rowm.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_hcr lin3e41_tow lin3e105_skel lin3e111_marg lin3e123_tg lin3e223_place lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e39_sz lin3e77_real lin3e17_ret lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e723_intro lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3f23_bottom lin3e714_step lin3xs6_z_e714_step lin3e131_foldw lin3e136_foldv lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v13_slot lin3xs6_z_v13_slot lin3v13_scan lin3xs6_z_v13_scan lin3x11_debris lin3xs6_z_x11_debris lin3e735_full lin3xs6_z_e735_full lin3v07_zero lin3xs6_z_v07_zero lin3b1_jump lin3m2_ahalf lin3e17_ret lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3i42_link lin3xs6_z_i42_link lin3v11_tierows lin3xs6_z_v11_tierows lin3x11_rowm lin3xs6_z_x11_rowm lin3e93_sweep.
From L3 Require Import lin3xd0_debris.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Open Scope nat_scope.
Theorem bottom_shortG mg P (fr:front) C0 G g1 gf q s :
 rOK mg -> rOK (mg+1) -> 129<=P -> shortOK P C0 G g1 gf -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P ->
 (fr=FE /\ stateG mg P (FE,3) q s \/ fr=FV /\ stateG mg P (FV,3) (S q) s) ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (FV,3) (q+4*P+13) e /\
  forall T,den (shortGaps P C0 G g1 gf T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L (D4 & Ch & (Cr & Cb) & (Gr & Gg) & Gb & G1r & Gp & Pb & Rb) Q Lim H. set (C:=Pnx P) in *. set (p:=2*P+2) in *.
 assert (I:129<=C) by (unfold C,Pnx;lia).
 pose proof (big_price C ltac:(lia)) as X1.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply p4_mono;unfold C,Pnx;lia).
 assert (Cost:forall j,j<=2*P+8 -> (BQ (q+j)<=p4 P)%Z) by (intros j J;apply small_cost;[lia|unfold limit in Lim;lia]).
 pose proof (Cost 0 ltac:(lia)) as S0. rewrite Nat.add_0_r in S0. pose proof (Cost 1 ltac:(lia)) as S1. pose proof (Cost 2 ltac:(lia)) as S2.
 pose proof (Cost (p+3) ltac:(unfold p;lia)) as S3. clear Cost. rewrite Nat.add_1_r in S1. replace (q+2) with (S (S q)) in S2 by lia.
 assert (Mk:exists a,vmk s C0=Some a /\ margin (mg+1) (p4 C) KE 1 (S q) 3 a).
 { destruct H as [[_ H]|[_ H]];unfold stateG in H;cbn [fst snd fK sH] in H.
   - pose proof (lift_any mg (p4 P) C KE 1 q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     destruct (bank_marker (mg+1) (p4 C) KE 1 q 3 s C0 R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & E & V).
     rewrite Cr in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     destruct (rejoin_any (mg+1) (p4 C) 1 (S q) s C0 R X1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)) as (a & E & V).
     rewrite Cr in V. exists a. exact (conj E V). }
 destruct Mk as (a & E1 & H1).
 destruct (bank_marker (mg+1) (p4 C) KE 1 (S q) 3 a G R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (b & E2 & H2).
 rewrite Gr in H2.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 assert (Sq:(BQ (S (S q))<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 C)%Z).
 { pose proof (pow4_L p) as E. rewrite <-p4_eq,p4S' in E. pose proof (p4_mono p C ltac:(unfold C,p,Pnx;lia)) as M1. pose proof (p4_mono P p ltac:(unfold p;lia)) as M2.
   pose proof (big_price P ltac:(lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
 destruct (zero_word (mg+1) C p (S (S q)) b g1 R1 ltac:(lia) ltac:(unfold p,C,Pnx;lia) ltac:(lia)
   ltac:(unfold p;lia) (proj1 Sq) (proj2 Sq) Gb ltac:(replace (S (S q)+p+1) with (q+(p+3)) by lia;lia) H2) as (c & Wd & H3).
 rewrite G1r in H3.
 destruct (lone_B (mg+1) P (S (S q)+p+3) c gf R ltac:(lia) D4 Ch ltac:(unfold C,Pnx in *;lia)
   ltac:(unfold p in *;lia) Pb Rb H3) as (e & It & End).
 assert (Mk1:vitemV s (VW (WM C0))=Some a) by exact E1. assert (Mk2:vitemV a (VW (WM G))=Some b) by exact E2.
 do 2 eexists. exists e. split.
 - exact (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok _ _ _ Mk1) (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok _ _ _ Mk2)
          (StepM_trans _ _ _ _ _ _ _ (zero_motion _ _ _ _ Wd) (vitemVM_ok _ _ _ It)))).
 - split;[replace (q+4*P+13) with (S (S q)+p+3+(2*P+3)+3) by (unfold p;lia);exact End|].
   intro T. unfold shortGaps. rewrite trailRuns_den,sRuns_den.
   replace (2*P+3) with (S p) by (unfold p;lia). rewrite WOv_fzB by (unfold p;lia).
   cbn [den]. rewrite frozen_rear. reflexivity.
Qed.
Lemma row_restS mg d r u h a C0 Gt g1 gf fr qa s :
 let P:=dP d in
 rOK mg -> rOK (mg+1) -> 129<=P -> lin3h97_row.rowOK d r u -> guardsV d r u h (S a) -> fr<>FV -> shortOK P C0 Gt g1 gf ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=qa -> qa+S a*(P+3)+h+4*P+16<=limit P ->
 stateG mg P (fr,3) qa s ->
 exists obj len e q',StepM s obj len e /\ stateG (mg+1) (Pnx P) (FV,3) q' e /\
  qa<=q'+1 /\ q'<=qa+S a*(P+3)+h+4*P+13 /\ qa+S a*(P+3)<=q'+1+savedCount d r u h (S a) /\
  forall T,den (rearAfter d r u h (S a) (shortGaps P C0 Gt g1 gf T)) 0inf=obj (den T 0inf).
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
 assert (Bot:exists o l e,StepM e2 o l e /\ stateG (mg+1) (Pnx P) (FV,3) (y+4*P+13) e /\
   forall T,den (shortGaps P C0 Gt g1 gf T) 0inf=o (den T 0inf)).
 { destruct ((match a with 0=>negb fb | S _=>true end) && tightAt d r u h)%bool;cbn [endF] in M2.
   - exact (bottom_shortG mg P FV C0 Gt g1 gf y e2 R0 R0' L Dg ltac:(lia) ltac:(lia) (or_intror (conj eq_refl M2))).
   - exact (bottom_shortG mg P FE C0 Gt g1 gf y e2 R0 R0' L Dg ltac:(lia) ltac:(lia) (or_introl (conj eq_refl M2))). }
 destruct Bot as (o & l & e & Run & M & D).
 do 3 eexists. exists (y+4*P+13).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
Theorem row_afterS mg d r u h m C0 Gt g1 gf fr lo hi q s :
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rowGuardM mg d r u h m (fr,3) lo hi -> hi+rowGrow d r u m+P+7<=limit P -> 129<=P -> shortOK P C0 Gt g1 gf -> u<m -> h<=u/2+1 -> lo<=q<=hi -> fr<>FV ->
 frontS mg P fr (q+c) s ->
 exists obj len e q',StepM s obj len e /\ stateG (mg+1) (Pnx P) (FV,3) q' e /\
  q<=q'+1 /\ q'<=q+rowGrow d r u m+(P+4) /\ q+(m-u)*(P+3)<=q'+1 /\
  forall T,den (rearAfter d r u h t (shortGaps P C0 Gt g1 gf T)) 0inf=obj (den T 0inf).
Proof.
 intros P t0 c0 G Hw Big Dg Um Hh Q Nf H. unfold rowGuardM,rowGrow in *. cbv zeta in G,Hw. fold P in G,Hw|-*.
 subst c0. subst t0.
 destruct (m-u) as [|a] eqn:Et;[lia|].
 assert (Es:savedCount d r u (u/2) (S a)=savedCount d r u h (S a)) by reflexivity.
 rewrite Es in *.
 remember (savedCount d r u h (S a)) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & _ & _ & _ & Lo & Hi).
 destruct (row_restS mg d r u h a C0 Gt g1 gf fr (q+c) s R0 R0' Big (Ok ltac:(lia)) Gd Nf Dg
   ltac:(fold P;lia) ltac:(fold P;lia) H)
   as (o2 & l2 & e & q' & Run & M & W1 & W2 & W3 & D). fold P in M,W1,W2,W3,D. rewrite <-Ec in W3.
 exists o2,l2,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
Qed.
Theorem met_front_rowsS M m fr q d r u h mm C0 Gt g1 gf ws lo hi (X:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in let sc:=savedCount d r u h (mm-u) in let f:=(FV,3) in
 dP d=P -> 129<=P -> u<mm -> h<=u/2+1 -> fr<>FV ->
 rowGuardM 9 d r u h mm (fr,3) (lo+2*length ws+1) hi -> hi+rowGrow d r u mm+P+7<=limit P -> shortOK P C0 Gt g1 gf ->
 rowsOKG2 10 (Pnx P) f lo (hi+rowGrow d r u mm+(P+4)) ws ->
 lo+2*length ws+1<=q<=hi ->
 metAt M m (frontS 9 P fr (q+sc)) (den (rearAfter d r u h (mm-u) (shortGaps P C0 Gt g1 gf (rowsRuns ws X)))) src ->
 exists dst q',src -[tm]->* dst /\ q<=q'+2*length ws+1 /\ q'<=q+rowGrow d r u mm+(P+4)+rowsGrow ws /\
  q+(mm-u)*(P+3)+rowsLowG ws<=q'+2*length ws+1 /\
  atGM M m (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontG2 f ws) q' X dst.
Proof.
 intros P sc f Ed Big Um Hh Nf G Hw Dg Rest Q Fm.
 set (Qe:=fun e:sst=>exists q2,q<=q2+2*length ws+1 /\ q2<=q+rowGrow d r u mm+(P+4)+rowsGrow ws /\
   q+(mm-u)*(P+3)+rowsLowG ws<=q2+2*length ws+1 /\
   stateG (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontG2 f ws) q2 e).
 match type of Fm with metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,frontS 9 P fr (q+sc) s -> exists ob len e,StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   assert (F':frontS 9 (dP d) fr (q+sc) s) by (rewrite Ed;exact F).
   destruct (row_afterS 9 d r u h mm C0 Gt g1 gf fr _ hi q s G ltac:(rewrite Ed;exact Hw) ltac:(rewrite Ed;exact Big) ltac:(rewrite Ed;exact Dg) Um Hh Q Nf F') as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
   rewrite Ed in M1,V1,D1.
   destruct (rows_linkG2_lo ws 10%Z (Pnx P) _ lo (hi+rowGrow d r u mm+(P+4)) q1 e1 Rest ltac:(lia) M1)
     as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
   pose proof (StepM_trans _ _ _ _ _ _ _ Run1 Run2) as Run.
   do 2 eexists. exists e2. split;[exact Run|]. split.
   - exists q2. split;[lia|]. split;[lia|]. split;[lia|]. exact M2.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (met_step M m _ Qe _ (den X) src St Fm) as (dst & Run & (e & W & G0 & t & (q2 & B1 & B2 & B3 & Fe) & Rp & Ec & Mt)).
 exists dst,q2. split;[exact Run|]. split;[exact B1|]. split;[exact B2|]. split;[exact B3|].
 exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
