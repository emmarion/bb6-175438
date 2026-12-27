From L3 Require Import b2_to_e25_far2 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e259_to_i38_budget e26_to_e485_digits e30_to_e40_chk
 e318_to_e675_turn e331_pack_to_pack e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit e648_to_x93_return e674_to_i47_put
 e678_to_e716_rear e697_to_h22_four e708_to_x04_series e714_to_x04_gap e725_space_to_space e734_to_x03_tape e741_to_v11_wordall e774_to_xf2_cut
 f17_to_h93_rows i03_to_v13_slot i03_to_zf0_contact w12_to_w14_rootg.
From BusyCoq Require BB62 TM.
From L3 Require lin3e35_kap.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e0_fastphi lin3e41_tow lin3e93_sweep lin3e9_unit.
Import lin3r_rules lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e38_sz lin3e41_tow lin3e111_int lin3e123_tg lin3e223_place
 lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e659_bound lin3e707_train lin3e716_rear lin3e717_paid lin3e594_prefix lin3e716_iter
 lin3e725_tag lin3e727_six lin3e727_object lin3e105_skel lin3e729_slots lin3f27_link lin3f27_fold lin3h97_link lin3e93_sweep lin3e714_train
 lin3e718_object lin3i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3v11_tierows lin3v13_link lin3f17_item lin3f17_row lin3e675_drop lin3e695_drop
 lin3e9_unit lin3e108_l1.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
(* Reading marker 0 of a row in the child's register: a train that is one short (lean_train_any), an unpaid visit whose place is lean (lean_zeroL), and
   either case together with a paid visit (gone_zeroL). *)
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
   ltac:(unfold j in *;(clear - G4 J L U; lia)) Y G4 B G) as (c & Z0 & V).
 destruct (scale_six mg P (rowK f) (rowH f) p ltac:(lia) L Jv ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;(clear - G4 J U; lia)) V) as (d & M & N0).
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
 lin3f17_row.rowAt mg P f q b s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ lin3f17_row.rowAt mg P false (q+P+3+m+(if f then 1 else 0)) 3 e /\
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
 pose proof (End u (q+P+2) U0 ltac:(fold P;(clear - F M1 P V p x; lia))) as G2. rewrite H0 in G2. fold P x in G2. destruct (G2 E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z) by (unfold t;(clear - E F G2 M1 P Z0 p x; lia)).
 assert (Z4:(4<=Z.of_N (t-2)%N)%Z) by (unfold t;(clear - E F G2 M1 P p t x; lia)).
 destruct (lean_train_any mg f P p q b s t R L F Q ltac:((clear - E F G2 M1 P V Z4 p t x; lia)) A Z4 Z1 G1) as (a & Tr & Va). fold j in Tr.
 destruct (lin3f17_row.row_unit mg P f s a _ _ gs (q+P+2) R L ltac:((clear - E F G2 L M1 P Q Z4 p t x; lia)) ltac:((clear - E F G2 Len M1 P V Z4 gs p t x; lia)) ltac:((clear - E F G2 Len M1 P Z4 gs p t x; lia)) T Out Tr Va) as (v & e & O & X & M).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+m+(if f then 1 else 0)) with (q+P+2+3+length gs-(if f then 0 else 1)) by (destruct f;(clear - E F G2 L Len M1 P Q Z4 gs p t x; lia)). exact M.
 - intro B. unfold putRear. rewrite H0. fold x.
   assert (Cost:Z.leb (tollL (dP d)) x=false) by (apply Z.leb_gt;exact (proj2 E)). rewrite Cost. unfold remainderAt. fold gs p.
   lazymatch type of Out with lin3e717_paid.endBounds _ _ ?g =>
     assert (Gl:forall a hs T,trailRuns [a] (trailRuns hs T)=trailRuns (a::hs) T) by reflexivity;
     unfold lin3e716_rear.leanRear,lin3e672_lean.behindLean,lin3e108_l1.leanRuns; cbv zeta; fold P x j t; rewrite Gl;
     lazymatch goal with |- @eq ?A (?h _ ?z) ?R => change (@eq A (h (trailRuns (sixGap P::leanGs p j t) (runsA p (Some g) (trailRuns gs B))) z) R) end end.
   rewrite (lin3e718_object.view_unit (sixGap P::leanGs p j t) p _ (trailRuns gs B) ltac:((clear - F P p; lia))),trailRuns_den,markers. reflexivity.
Qed.
Theorem gone_zeroL d r u0 mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 (1<=mg)%Z -> 128<=P -> lin3e695_drop.linedUp d -> lin3f27_link.midOK d r u0 -> lin3f27_link.leanOK d r u0 -> u0<=u ->
 wideMarker d r u=0 -> 1<m -> lin3e725_tag.pricesFit d r u m -> lin3e716_turn.digitOK d r u ->
 64<=q -> q+P+4+m<=limit P -> (AP P<x)%Z ->
 ((tollL P<=x)%Z -> lin3e717_paid.endBounds P (q+P+1) (Z.to_N (x-tollL P))) ->
 lin3f17_row.rowAt mg P f q b s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ lin3f17_row.rowAt mg P false (q+P+3+m+(if f then 1 else 0)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros P x R L Ln Mid End U0 H0 M1 G Di Q V E Fee A. destruct (Z_le_gt_dec (tollL P) x) as [T|T].
 - exact (lin3xe9_read.paid_zeroL d r mg f u m q b s R L H0 ltac:(lia) G Q V T (Fee T) A).
 - exact (lean_zeroL d r u0 mg f u m q b s R L Ln Mid End U0 H0 M1 G Di Q V (conj E (Z.gt_lt _ _ T)) A).
Qed.
