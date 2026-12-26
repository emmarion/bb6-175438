(* lin3xs6_z_xf5_read: lin3xf5_read WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xf5_read. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xe9_read lin3xs6_z_xe9_read lin3w14_rootg lin3w13_rootg lin3w23_marker lin3f17_item lin3xs6_z_f17_item lin3e695_drop lin3e675_drop lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3w02_s16gen lin3e257_measured lin3e504_hist lin3e35_kap lin3f17_row lin3xs6_z_f17_row lin3f26_generic lin3f79_base lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_int lin3e123_tg lin3e17_val lin3e20_zone lin3e223_place lin3e227_upper lin3e331_unit lin3e35_hcr lin3e38_sz lin3e41_tow lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e707_train lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e718_object lin3e725_tag lin3e727_object lin3xs6_z_e727_object lin3e727_six lin3xs6_z_e727_six lin3e729_slots lin3e93_sweep lin3f26_generic lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f56_lean lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3r_rules lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_front lin3xs6_z_x92_front.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e38_sz lin3e41_tow lin3e105_skel lin3e111_int lin3e123_tg lin3e223_place lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e659_bound lin3e707_train lin3e714_train lin3xs6_z_e714_train lin3e716_rear lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e727_object lin3xs6_z_e727_object lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e729_slots lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link.
From L3 Require Import lin3f17_item lin3xs6_z_f17_item lin3f17_row lin3xs6_z_f17_row lin3e675_drop lin3e695_drop lin3e9_unit lin3e108_l1.
From L3 Require Import lin3xf5_read.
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
Local Open Scope nat_scope.
Theorem lean_train_any mg f P p q b s t :
 let j:=P-p-1 in
 (1<=mg)%Z -> 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> rowAt mg P f q b s ->
 (4<=Z.of_N (t-2)%N)%Z -> (Z.of_N (t-2)%N<=64*p4 P)%Z -> (lin3e111_marg.BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ rowAt mg P f (q+P+2) 2 d.
Proof.
 intros j R L J Q U F G4 B G. pose proof (rowK_ok f) as Jv.
 assert (Rg:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E1. rewrite <-p4_eq,p4S' in E1. pose proof (big_price P L). lia. }
 unfold rowAt in F.
 destruct (scale_marker mg P (rowK f) (rowH f) q b s _ R L ltac:(lia) Jv F Rg) as (a & E & D).
 unfold sixGap in D. rewrite six_res in D.
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (high_series mg (rowK f) (rowH f) R Jv P p _ L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D)
   as (b0 & X & Y). rewrite A in Y.
 destruct (splice_read mg (rowK f) (rowH f) R Jv P p (S q+j) b0 (t-2)%N L ltac:(lia) ltac:(lia)
   ltac:(unfold j in *;lia) Y G4 B G) as (c & Z0 & V).
 destruct (scale_six mg P (rowK f) (rowH f) p ltac:(lia) L Jv ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;lia) V) as (d & M & N0).
 exists d. split.
 - rewrite lean_fast. unfold fast_lean. cbn [app vtrain]. rewrite E,<-app_assoc,vtrain_app,X.
   rewrite vtrain_app. unfold sixGap in Z0. rewrite Z0. exact M.
 - replace (q+P+2) with (S q+j+2+p) by (unfold j;lia). exact N0.
Qed.
Theorem lean_zeroL d r u0 mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 (1<=mg)%Z -> 128<=P -> lin3e695_drop.linedUp d -> lin3f27_link.midOK d r u0 -> lin3f27_link.leanOK d r u0 -> u0<=u ->
 wideMarker d r u=0 -> 1<m -> lin3e725_tag.pricesFit d r u m -> lin3e716_turn.digitOK d r u ->
 64<=q -> q+P+4+m<=limit P -> (AP P<x<tollL P)%Z ->
 lin3xs6_z_f17_row.rowAt mg P f q b s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ lin3xs6_z_f17_row.rowAt mg P false (q+P+3+m+(if f then 1 else 0)) 3 e /\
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
 assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z) by (unfold t;lia).
 assert (Z4:(4<=Z.of_N (t-2)%N)%Z) by (unfold t;lia).
 destruct (lean_train_any mg f P p q b s t R L F Q ltac:(lia) A Z4 Z1 G1) as (a & Tr & Va). fold j in Tr.
 destruct (lin3xs6_z_f17_row.row_unit mg P f s a _ _ gs (q+P+2) R L ltac:(lia) ltac:(lia) ltac:(lia) T Out Tr Va) as (v & e & O & X & M).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+m+(if f then 1 else 0)) with (q+P+2+3+length gs-(if f then 0 else 1)) by (destruct f;lia). exact M.
 - intro B. unfold putRear. rewrite H0. fold x.
   assert (Cost:Z.leb (tollL (dP d)) x=false) by (apply Z.leb_gt;exact (proj2 E)). rewrite Cost. unfold remainderAt. fold gs p.
   match type of Out with lin3e717_paid.endBounds _ _ ?g =>
     change (leanRear d r u 0 p (trailRuns gs B)) with
       (trailRuns (sixGap P::leanGs p j t) (runsA p (Some g) (trailRuns gs B))) end.
   rewrite (lin3e718_object.view_unit (sixGap P::leanGs p j t) p _ (trailRuns gs B) ltac:(lia)),trailRuns_den,markers. reflexivity.
Qed.
Theorem gone_zeroL d r u0 mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 (1<=mg)%Z -> 128<=P -> lin3e695_drop.linedUp d -> lin3f27_link.midOK d r u0 -> lin3f27_link.leanOK d r u0 -> u0<=u ->
 wideMarker d r u=0 -> 1<m -> lin3e725_tag.pricesFit d r u m -> lin3e716_turn.digitOK d r u ->
 64<=q -> q+P+4+m<=limit P -> (AP P<x)%Z ->
 ((tollL P<=x)%Z -> lin3e717_paid.endBounds P (q+P+1) (Z.to_N (x-tollL P))) ->
 lin3xs6_z_f17_row.rowAt mg P f q b s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ lin3xs6_z_f17_row.rowAt mg P false (q+P+3+m+(if f then 1 else 0)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros P x R L Ln Mid End U0 H0 M1 G Di Q V E Fee A. destruct (Z_le_gt_dec (tollL P) x) as [T|T].
 - exact (lin3xs6_z_xe9_read.paid_zeroL d r mg f u m q b s R L H0 ltac:(lia) G Q V T (Fee T) A).
 - exact (lean_zeroL d r u0 mg f u m q b s R L Ln Mid End U0 H0 M1 G Di Q V (conj E (Z.gt_lt _ _ T)) A).
Qed.
