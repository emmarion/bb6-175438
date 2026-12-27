From L3 Require Import b2_to_e25_far2 e103_to_xv8_ftr e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e20_to_ex5_tie e239_to_e506_start e259_to_i38_budget e318_to_e675_turn e331_pack_to_pack e445_to_i49_final e448_to_f23_slots e491_to_e706_join
 e674_to_i47_put e678_to_e716_rear e714_to_x04_gap e725_space_to_space e734_to_x03_tape e741_to_v11_wordall f17_to_h93_rows i03_to_zf0_contact.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e41_tow lin3e93_sweep lin3e0_fastphi.
Import lin3b2_rle lin3e9_unit lin3e17_val lin3e20_zone lin3e41_tow lin3e108_l1 lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order
 lin3e659_bound lin3e675_drop lin3e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop
 lin3e725_tag lin3e727_six lin3e727_object lin3e93_sweep lin3h97_scan lin3i03_meter lin3e0_fastphi lin3e111_marg lin3e727_middle.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
(* The same readings as in lin3xf5_read for the register of the pinch and the fold (relation funding): short_train_any, lean_zero, gone_zero. *)
Theorem short_train_any r f P p q b0 s t :
 let j:=P-p-1 in
 (1<=r)%Z -> 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> funding r f P q b0 s ->
 (4<=Z.of_N (t-2)%N<=64*p4 P)%Z -> (BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ funding r f P (q+P+2) 2 d.
Proof.
 intros j R0 L J Q U F B G.
 destruct (lin3x92_scan.start_six_c r f P q b0 s R0 L ltac:(lia) F) as (a & E & D).
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (run_sixes r f P p _ R0 L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D)
   as (b & X & Y). rewrite A in Y.
 destruct (splice_pair r f P p (S q+j) b (t-2)%N R0 L ltac:(lia) ltac:(lia)
   ltac:(unfold j in *;lia) Y B G) as (c & Z0 & R).
 destruct (scale_six r P (initialK f) (initialH f) p ltac:((clear - R0; lia)) L (activeK f) ltac:(clear - J;lia)
   (S q+j+2) c ltac:(clear - B J Q j;lia) ltac:(unfold j in *;(clear - B J U;lia)) R) as (d & M & N0).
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
 pose proof (Mid u (S (S q+j)) p U0 ltac:(fold P;unfold j;(clear - F L M1 P V p x;lia))) as G1. rewrite H0 in G1. fold P x in G1. specialize (G1 (proj2 E) D).
 pose proof (End u (q+P+2) U0 ltac:(fold P;lia)) as G2. rewrite H0 in G2. fold P x in G2. destruct (G2 E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z) by (unfold t;(clear - E F G2 M1 P Z0 p x; lia)).
 destruct (short_train_any mg f P p q b s t R L F Q ltac:((clear - E F G2 M1 P V Z1 p t x; lia)) A Z1 G1) as (a & Tr & Va). fold j in Tr.
 destruct (lin3e727_object.close_unit mg f P (q+P+2) a s ((sixGap P::leanGs p j t)++dtsN p) _ gs R L ltac:((clear - E F G2 L M1 P Q Z1 p t x; lia)) ltac:((clear - E F G2 Len M1 P V Z1 gs p t x; lia)) ltac:((clear - E F G2 Len M1 P Z1 gs p t x; lia)) T Tr Va Out) as (v & e & O & X & M).
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (trainM_ok _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+m) with (q+P+2+2+length gs) by (clear - E F G2 Len M1 P Z1 gs p t x; lia). exact M.
 - intro B. unfold putRear. rewrite H0. fold x.
   assert (Cost:Z.leb (tollL (dP d)) x=false) by (apply Z.leb_gt;exact (proj2 E)). rewrite Cost. unfold remainderAt. fold gs p.
   lazymatch type of Out with lin3e717_paid.endBounds _ _ ?g =>
     assert (Gl:forall a hs T,trailRuns [a] (trailRuns hs T)=trailRuns (a::hs) T) by reflexivity;
     unfold lin3e716_rear.leanRear,lin3e672_lean.behindLean,lin3e108_l1.leanRuns; cbv zeta; fold P x j t; rewrite Gl;
     lazymatch goal with |- @eq ?A (?h _ ?z) ?R => change (@eq A (h (trailRuns (sixGap P::leanGs p j t) (runsA p (Some g) (trailRuns gs B))) z) R) end end.
   rewrite (view_unit (sixGap P::leanGs p j t) p _ (trailRuns gs B) ltac:(clear - F P p;lia)),trailRuns_den,markers. reflexivity.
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
 - exact (lin3x92_scan.paid_zero d r mg f u m q b s R L H0 ltac:(lia) G Q V T (Fee T) A).
 - exact (lean_zero d r u0 mg f u m q b s R L Ln Mid End U0 H0 M1 G Di Q V (conj E (Z.gt_lt _ _ T)) A).
Qed.
