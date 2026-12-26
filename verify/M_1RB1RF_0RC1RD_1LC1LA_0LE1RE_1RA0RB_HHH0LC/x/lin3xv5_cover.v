From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e720_land lin3e729_inner lin3e729_slots lin3e756_wide lin3e769_width lin3e774_inside lin3e785_join lin3e786_fields lin3e786_switch lin3e787_site lin3e93_sweep lin3ex4_pass lin3ex4_root lin3f27_fold lin3f27_link lin3f34_rows lin3f49_tail lin3h97_link lin3i03_meter lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i47_put lin3i48_level lin3i48_shape lin3i49_final lin3i49_form lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v05_step lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_fold lin3v11_rear lin3v11_tielevel lin3v13_link lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_root lin3v18_facew lin3v18_second lin3w03_size lin3w11_size lin3w12_guards lin3w12_rowg lin3w48_c_w12_level lin3w48_c_w17_rest lin3w48_c_w29_pinch lin3x47_face lin3x47_link lin3xb7_link lin3xi2_face lin3xi2_gone lin3xi2_link lin3xi2_num lin3xi2_rear lin3xi2_seed lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xi2_visit lin3xs4_stop lin3xs4_product lin3xs4_parts lin3e786_test.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
From L3 Require lin3xt2_prod lin3xt2_even lin3xt2_root lin3xs4_roots lin3xs4_product lin3xs4_parts lin3xs4_stop lin3x05_case lin3x05_site lin3x05_shape lin3x05_cross lin3x05_guard lin3w22_mid lin3w48_c_w43_level lin3w43_face lin3xh1_root lin3xh1_contact lin3xo5_root lin3w23_marker lin3w48_c_w18_pinch lin3ex4_root lin3xt7_root lin3e774_residue lin3e772_index lin3e9_unit lin3e227_upper lin3e83_law lin3e696_last lin3x05_shape lin3xv1_margin lin3w03_size lin3w11_size lin3w48_c_w29_pinch lin3v13_scan lin3i08_join lin3e786_switch lin3e570_row.
From L3 Require lin3xv2_cover lin3xv5_root lin3e773_lower lin3w43_root lin3i08_join lin3v10_fold lin3w23_marker lin3e83_law lin3i42_link lin3e669_origin.
Local Notation contact := lin3x05_guard.contact.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation StopOK := lin3xs4_stop.StopOK.
(* lin3xv5_cover (lin3xv5, 2026-12-25).  The root gap GAP_occ_one of lin3xv2_cover (C = 1 mod 4, 22 X < A, x <= AP) splits at 15 A = 352 X (SIMULATED at P = 4, 5, work/lin3xv5/NOTES.md):
   below, the machine does the same merge as the High law (lin3w43_face.enter_high already holds: highPrice reaches 15 A <= 352 X); only the next row's guard was proved up to 2x <= 11 X.
   lin3xv5_slot / lin3xv5_root widen that guard to x <= 6 X.  Here: the root part for 22 X < A, 15 A <= 352 X at one visit (occ_wide_ok), and root_cover2 = root_cover with GAP_occ_one
   shrunk to 352 X < 15 A (GAP_occ_one2) and K6 widened to the same top (COUPLED_K6W: two visits, 16 X < A, 15 A <= 352 X).  Not a statement that the machine never halts. *)
Section Gaps2.
Variable k : nat.
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation x := (contact k).
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
(* occupied root at C = 1 mod 4 above the merge: 352/15 X < A, x <= AP (about 5.87 X < x <= 8 X).  SIMULATED: a new finite tape (the "short child", W(2P+2) and below 472/15 X, W(2P+1) above) *)
Definition GAP_occ_one2 : Prop := C mod 4=1 /\ (352*X<15*A /\ x<=lin3e9_unit.AP P)%Z.
End Gaps2.
(* K6 widened: occupied root at C = 1 mod 4 with 16 X < A, 15 A <= 352 X, two visits: the root guard at two visits is proved only for x <= 4 X *)
Definition COUPLED_K6W (n0 mm:nat) : Prop := let k:=level (S n0) in rootDate k mod 4=1 /\
 (16*4^Z.of_nat (upperP k)<12*Z.of_nat (upperP k)+16+4*contact k /\ 15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k) /\ contact k<=lin3e9_unit.AP (upperP k))%Z /\ mm=S (S (lastTurn k)).
Section Cover2.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Lemma K7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma Big : 2*(8*k+64)<=C. Proof. exact (lin3x05_shape.root_big n z Kz). Qed.
Lemma markQ : 0<wideMarker d r q. Proof. exact (lin3w23_marker.last_marker k K7 P64). Qed.
(* lin3xs4_roots.occ_root at C = 1 mod 4, one visit, contact up to 6 X *)
Theorem occ_root_v : C mod 4=1 -> (contact k<=lin3e9_unit.AP (dP d))%Z -> (contact k<=6*4^Z.of_nat P)%Z ->
 lin3xs4_product.RootOK n0 (S q) (lin3xs4_roots.occR n0 F1).
Proof.
 intros M XA X6.
 assert (Od:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct (lin3x05_guard.occ_layers k K7 markQ Od XA) as (Cq & _).
 destruct (lin3xv5_root.slots_v k K7 ltac:(pose proof Big;lia) M X6) as (_ & Fr).
 split;[split;[cbn;clear;lia|intro Xe;exfalso;exact (Xe eq_refl)]|]. split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half (S C))|]. split;[exact Fr|]. split;[exact I|].
 intros fr lo hi Nf Lo Hi. rewrite <-(lin3i08_join.root_scale k) in Lo,Hi.
 exact (proj1 (proj2 (proj2 (lin3xv5_root.guard_v k fr lo hi K7 M XA X6 Big markQ Nf Lo Hi)))).
Qed.
(* THE NEW ROOT PART: C = 1 mod 4, 16 X < A, 15 A <= 352 X, one visit (covers 22 X < A <= 352/15 X, the lower part of GAP_occ_one, and re-proves K6's band at one visit) *)
Theorem occ_wide_ok : C mod 4=1 -> (16*4^Z.of_nat P<12*Z.of_nat P+16+4*contact k)%Z -> (15*(12*Z.of_nat P+16+4*contact k)<=352*4^Z.of_nat P)%Z ->
 lin3xv2_cover.ROOT_OK n0 z (S q).
Proof.
 intros M Lo Hi. pose proof K7 as K. pose proof (lin3xv2_cover.X_big n0 z Kz) as XB.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0.
 pose proof (proj1 (lin3e669_origin.bottom_ready k K)) as V. pose proof (proj1 (proj2 V)) as Reg.
 assert (Od:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 assert (Sc:dP (lowD k 3)=P) by (symmetry;exact (lin3i08_join.root_scale k)).
 assert (X0':(0<=contact k)%Z).
 { pose proof (lin3w22_mid.upper_big k K) as G. change (2^20)%Z with 1048576%Z in G. lia. }
 assert (Pr:lin3e773_lower.retryPrice (lowD k 3) (contact k)).
 { split;[exact X0'|]. unfold lin3e773_lower.retryBand,lin3e772_index.chargeAt. cbv zeta. rewrite Sc. right. split;lia. }
 pose proof (proj1 (lin3e773_lower.retry_limits _ _ Reg Pr)) as XA.
 apply (lin3xv2_cover.old_ok n0 z Kz (S q) (S C) (lin3xs4_roots.occR n0 F1)).
 - intros _. apply occ_root_v;[exact M|exact XA|lia].
 - exact (lin3xs4_roots.occ_law n0 F1 (lin3w43_face.enter_high n K M (conj Od Pr))).
Qed.
(* THE COVER, root coordinate, with GAP_occ_one shrunk to 352/15 X < A and K6 widened to 15 A <= 352 X *)
Theorem root_cover2 mm : lin3xs4_parts.Vis n0 mm ->
 lin3xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k \/ GAP_occ_one2 k \/ lin3xv2_cover.GAP_occ_three k \/ lin3xv2_cover.GAP_miss_odd k \/ lin3xv2_cover.GAP_miss_even k \/ lin3xv2_cover.COUPLED_K3 k \/ COUPLED_K6W n0 mm.
Proof.
 intro V. pose proof (lin3xv2_cover.root_cover n0 z Kz P64 mm V) as Co.
 destruct Co as [O|[G|[G|[G|[G|[G|[G|G]]]]]]].
 - left. exact O.
 - right. left. exact G.
 - destruct G as (M & A22 & XA).
   destruct (Z_le_gt_dec (15*(12*Z.of_nat P+16+4*contact k)) (352*4^Z.of_nat P)) as [Hi|Hi];[|do 2 right;left;split;[exact M|split;lia]].
   destruct V as [E|(E & _)].
   + left. rewrite E. exact (occ_wide_ok M ltac:(pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia));lia) Hi).
   + do 7 right. unfold COUPLED_K6W. cbv zeta. split;[exact M|split;[|exact E]]. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)). lia.
 - do 3 right. left. exact G.
 - do 4 right. left. exact G.
 - do 5 right. left. exact G.
 - do 6 right. left. exact G.
 - do 7 right. unfold lin3xv2_cover.COUPLED_K6 in G. cbv zeta in G. destruct G as (M & B & E).
   unfold COUPLED_K6W. cbv zeta. split;[exact M|split;[|exact E]]. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)). lia.
Qed.
End Cover2.
