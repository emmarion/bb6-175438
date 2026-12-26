(* lin3xs6_z_xe9_read: lin3xe9_read WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xe9_read. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3f17_row lin3xs6_z_f17_row lin3f26_generic lin3f79_base lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_int lin3e123_tg lin3e17_val lin3e20_zone lin3e223_place lin3e227_upper lin3e331_unit lin3e35_hcr lin3e38_sz lin3e41_tow lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e707_train lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e718_object lin3e725_tag lin3e727_object lin3xs6_z_e727_object lin3e727_six lin3xs6_z_e727_six lin3e729_slots lin3e93_sweep lin3f26_generic lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f56_lean lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3r_rules lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_front lin3xs6_z_x92_front.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e38_sz lin3e41_tow lin3e105_skel lin3e111_int lin3e123_tg lin3e223_place lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e659_bound lin3e707_train lin3e714_train lin3xs6_z_e714_train lin3e716_rear lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e727_object lin3xs6_z_e727_object lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e729_slots lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link.
From L3 Require Import lin3xe9_read.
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
Theorem paid_zeroL d r mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 (1<=mg)%Z -> 128<=P -> wideMarker d r u=0 -> 0<m -> lin3e725_tag.pricesFit d r u m ->
 64<=q -> q+P+4+m<=limit P ->
 (tollL P<=x)%Z -> lin3e717_paid.endBounds P (q+P+1) (Z.to_N (x-tollL P)) ->
 lin3xs6_z_f17_row.rowAt mg P f q b s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ lin3xs6_z_f17_row.rowAt mg P false (q+P+3+m+(if f then 1 else 0)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros P x R L H0 M0 G Q V Cost E A.
 destruct (lin3f26_generic.row_remaining d r u m 0 G) as [Len T].
 set (hs:=skipn 0 (passGaps d r u m)) in *.
 assert (Rg:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E1. rewrite <-p4_eq,p4S' in E1. pose proof (big_price P L). lia. }
 unfold lin3xs6_z_f17_row.rowAt in A.
 destruct (scale_marker mg P (lin3f17_row.rowK f) (lin3f17_row.rowH f) q b s _ R L ltac:(lia) (lin3f17_row.rowK_ok f) A Rg) as (a & Ea & Va).
 unfold sixGap in Va. rewrite six_res in Va.
 destruct (scale_six mg P (lin3f17_row.rowK f) (lin3f17_row.rowH f) P R L (lin3f17_row.rowK_ok f) (le_n _) (S q) a ltac:(lia) ltac:(lia) Va) as (a2 & Tr & V2).
 replace (S q+P) with (q+P+1) in V2 by lia.
 assert (Tr':vtrain s ([sixGap P]++dtsN P)=Some a2) by (cbn [app vtrain];rewrite Ea;exact Tr).
 destruct (lin3xs6_z_f17_row.row_unit mg P f s a2 _ _ hs (q+P+1) R L ltac:(lia) ltac:(lia) ltac:(lia) T E Tr' V2) as (v & e & O & X & M).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+m+(if f then 1 else 0)) with (q+P+1+3+length hs-(if f then 0 else 1)) by (destruct f;lia). exact M.
 - intro B. unfold putRear. rewrite H0. fold x. apply Z.leb_le in Cost. fold P. rewrite Cost.
   unfold paidRear,remainderAt. fold hs. fold P. fold x.
   rewrite (lin3e718_object.view_unit [sixGap P] P _ (trailRuns hs B) ltac:(lia)),trailRuns_den,markers. reflexivity.
Qed.
