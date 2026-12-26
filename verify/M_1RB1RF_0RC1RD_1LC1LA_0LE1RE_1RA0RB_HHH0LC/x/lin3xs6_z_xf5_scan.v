(* lin3xs6_z_xf5_scan: lin3xf5_scan WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xf5_scan. *)
From BusyCoq Require Individual62.
From L3 Require lin3x92_scan lin3xs6_z_x92_scan lin3e727_middle lin3xs6_z_e727_middle lin3f27_link lin3xs6_z_f27_link lin3e716_turn lin3e695_drop lin3e111_marg lin3b2_rle lin3e108_l1 lin3e17_val lin3e20_zone lin3e227_upper lin3e331_unit lin3e41_tow lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e675_drop lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e716_rear lin3e717_paid lin3e718_object lin3e725_tag lin3e727_middle lin3xs6_z_e727_middle lin3e727_object lin3xs6_z_e727_object lin3e727_six lin3xs6_z_e727_six lin3e93_sweep lin3e9_unit lin3f26_generic lin3h97_row lin3h97_scan lin3i03_meter.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_unit lin3e17_val lin3e20_zone lin3e41_tow lin3e108_l1 lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e659_bound lin3e675_drop lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e727_middle lin3xs6_z_e727_middle lin3e727_object lin3xs6_z_e727_object lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep lin3h97_scan lin3i03_meter.
From L3 Require Import lin3e0_fastphi lin3e111_marg lin3e727_middle lin3xs6_z_e727_middle.
From L3 Require Import lin3xf5_scan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Theorem short_train_any r f P p q b0 s t :
 let j:=P-p-1 in
 (1<=r)%Z -> 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> funding r f P q b0 s ->
 (4<=Z.of_N (t-2)%N<=64*p4 P)%Z -> (BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ funding r f P (q+P+2) 2 d.
Proof.
 intros j R0 L J Q U F B G.
 destruct (lin3xs6_z_x92_scan.start_six_c r f P q b0 s R0 L ltac:(lia) F) as (a & E & D).
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (run_sixes r f P p _ R0 L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D)
   as (b & X & Y). rewrite A in Y.
 destruct (splice_pair r f P p (S q+j) b (t-2)%N R0 L ltac:(lia) ltac:(lia)
   ltac:(unfold j in *;lia) Y B G) as (c & Z0 & R).
 destruct (scale_six r P (initialK f) (initialH f) p ltac:(lia) L (activeK f) ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;lia) R) as (d & M & N0).
 exists d. split.
 - rewrite lean_fast. unfold fast_lean. cbn [app vtrain]. rewrite E,<-app_assoc,vtrain_app,X.
   rewrite vtrain_app. unfold sixGap in Z0. rewrite Z0. exact M.
 - replace (q+P+2) with (S q+j+2+p) by (unfold j;lia). exact N0.
Qed.
Theorem lean_zero d r u0 mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 (1<=mg)%Z -> 128<=P -> linedUp d -> lin3f27_link.midOK d r u0 -> lin3f27_link.leanOK d r u0 -> u0<=u ->
 wideMarker d r u=0 -> 1<m -> pricesFit d r u m -> lin3e716_turn.digitOK d r u ->
 64<=q -> q+P+4+m<=limit P -> (AP P<x<tollL P)%Z ->
 funding mg f P q b s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+3+m) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros P x R L Ln Mid End U0 H0 M1 G Di Q V E A.
 unfold lin3e716_turn.digitOK in Di. rewrite H0 in Di. fold x in Di.
 assert (D:dropAt d x (fall d x)) by exact (proj2 (aligned_drop d x Ln Di E)).
 set (p:=fall d x) in *.
 destruct (lin3f26_generic.row_remaining d r u m 1 G) as [Len T].
 set (gs:=skipn 1 (passGaps d r u m)) in *.
 set (j:=P-p-1). assert (F:1<=p<P) by exact (proj1 D).
 pose proof (Mid u (S (S q+j)) p U0 ltac:(fold P;unfold j;lia)) as G1. rewrite H0 in G1. fold P x in G1. specialize (G1 (proj2 E) D).
 pose proof (End u (q+P+2) U0 ltac:(fold P;lia)) as G2. rewrite H0 in G2. fold P x in G2. destruct (G2 E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z) by (unfold t;lia).
 destruct (short_train_any mg f P p q b s t R L F Q ltac:(lia) A Z1 G1) as (a & Tr & Va). fold j in Tr.
 destruct (lin3xs6_z_e727_object.close_unit mg f P (q+P+2) a s ((sixGap P::leanGs p j t)++dtsN p) _ gs R L ltac:(lia) ltac:(lia) ltac:(lia) T Tr Va Out) as (v & e & O & X & M).
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (trainM_ok _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+m) with (q+P+2+2+length gs) by lia. exact M.
 - intro B. unfold putRear. rewrite H0. fold x.
   assert (Cost:Z.leb (tollL (dP d)) x=false) by (apply Z.leb_gt;exact (proj2 E)). rewrite Cost. unfold remainderAt. fold gs p.
   match type of Out with lin3e717_paid.endBounds _ _ ?g =>
     change (leanRear d r u 0 p (trailRuns gs B)) with
       (trailRuns (sixGap P::leanGs p j t) (runsA p (Some g) (trailRuns gs B))) end.
   rewrite (view_unit (sixGap P::leanGs p j t) p _ (trailRuns gs B) ltac:(lia)),trailRuns_den,markers. reflexivity.
Qed.
Theorem gone_zero d r u0 mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 (1<=mg)%Z -> 128<=P -> linedUp d -> lin3f27_link.midOK d r u0 -> lin3f27_link.leanOK d r u0 -> u0<=u ->
 wideMarker d r u=0 -> 1<m -> pricesFit d r u m -> lin3e716_turn.digitOK d r u ->
 64<=q -> q+P+4+m<=limit P -> (AP P<x)%Z ->
 ((tollL P<=x)%Z -> endBounds P (q+P+1) (Z.to_N (x-tollL P))) ->
 funding mg f P q b s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+3+m) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros P x R L Ln Mid End U0 H0 M1 G Di Q V E Fee A. destruct (Z_le_gt_dec (tollL P) x) as [T|T].
 - exact (lin3xs6_z_x92_scan.paid_zero d r mg f u m q b s R L H0 ltac:(lia) G Q V T (Fee T) A).
 - exact (lean_zero d r u0 mg f u m q b s R L Ln Mid End U0 H0 M1 G Di Q V (conj E (Z.gt_lt _ _ T)) A).
Qed.
