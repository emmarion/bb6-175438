From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e720_land lin3e729_inner lin3e756_wide lin3e769_width lin3e774_inside lin3e785_join lin3e786_fields lin3e786_switch lin3e786_test lin3e787_site lin3e83_law lin3ex4_pass lin3ex4_root lin3f10_guard lin3f27_fold lin3f27_link lin3f34_rows lin3f49_tail lin3i03_meter lin3i08_join lin3i08_ten lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i48_level lin3i48_shape lin3i49_final lin3i49_form lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v05_step lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_fold lin3v11_rear lin3v11_tie lin3v11_tielevel lin3v11_tierows lin3v13_link lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_root lin3v18_facew lin3v18_second lin3v18_slot lin3w03_size lin3w11_rows lin3w11_size lin3w12_guards lin3w12_rowg lin3w24_tight lin3w35_link lin3w35_second lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_c_w16_occrow lin3w48_c_w17_rest lin3w48_c_w18_low lin3x05_one lin3x05_pass lin3x05_slot lin3xb7_link lin3xe2_num lin3xi2_face lin3xi2_gone lin3xi2_link lin3xi2_num lin3xi2_rear lin3xi2_seed lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xi2_visit lin3xp7_gone lin3xs4_gone lin3xs4_parts lin3xs4_product lin3xs4_stop.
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
(* lin3xs4_rows (gen_product.py rows, stage lin3xs4): THE ROW PARTS: second row paid / unpaid / tight / with one more visit (paid, marker gone, unpaid odd), the rows above in any form lin3xe2 proves, and the zero second row *)
Local Transparent lin3e786_switch.secondOut.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation botG := lin3i42_link.botG.
Local Notation linkOK := lin3xb7_link.linkOK.
Local Notation atRoot := lin3e786_fields.atRoot.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation rootD := lin3xs4_product.rootD.
Local Notation mkRoot := lin3xs4_product.mkRoot.
Local Notation rF := lin3xs4_product.rF.
Local Notation rearOf := lin3xs4_product.rearOf.
Local Notation RootOK := lin3xs4_product.RootOK.
Local Notation EntryOK := lin3xs4_product.EntryOK.
Local Notation RowsOK := lin3xs4_product.RowsOK.
Local Notation topOK := lin3xs4_product.topOK.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation secondRow := lin3i48_shape.secondRow.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation slots := lin3e720_land.slots.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation SecondOK := (lin3xs4_parts.SecondOK).
Local Notation secondIs := lin3xe2_num.secondIs.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation d2 := lin3e437_six.secondD.
Local Notation r2 := lin3e554_source.initialUpper.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation secondToll := lin3e786_switch.secondToll.
From L3 Require lin3xs4_rows lin3xs4_tails lin3xs4_fourA lin3exv_edge lin3exv_dates lin3exv_two lin3exv_link lin3xi2_face.
(* lin3xs4_four (gen_four.py): part instances without a test on the next row's marker 0, from lin3exv (saved or gone is total) *)
Local Notation final_more := lin3xs4_rows.final_more.
Local Notation grow_more := lin3xs4_rows.grow_more.
Section Four.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
(* row two PAID over an occupied root at C = 3 mod 4: only the row's own test at its ordinary last date *)
Theorem second_ok_occ f X F U2 : f<>FV -> 20<=C -> C mod 4=3 -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F -> Z.of_nat (horizonX k)=U2 ->
 lin3w48_c_w12_level.cutT k 0 U2 (F+1) X=true -> lin3w48_c_w12_level.bigT k U2=true -> SecondOK n0 z f (secondOcc k) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U2)).
Proof.
 intros Nf L M X4 EX EF V2 Lv B2. assert (L':12<=C) by (clear - L;lia). assert (Gw:16*rowsGrow [secondOcc k]<=16*rowsGrow [secondRow k]+dP (profile k (S z))).
 { unfold lin3x05_pass.secondOcc,secondRow. cbv zeta. rewrite (final_more n0 L' M). eapply grow_more;[exact Kz|exact Z1|exact (lin3v18_second.horizon_final k k7)|reflexivity]. }
 destruct (lin3exv_dates.two_total k k7 M L X4) as [Sv|G].
   + pose proof (lin3exv_two.row_twoS k X F U2 k7 EX V2 EF Lv B2 Sv f) as R2.
     eapply lin3xs4_rows.second_ok_free;[reflexivity|exact Gw|]. unfold lin3x05_pass.secondOcc. cbv zeta. rewrite (final_more n0 L' M). exact R2.
   + split;[exact Gw|].
     destruct (lin3xs4_fourA.two_spent k X F U2 k7 EX EF Lv B2 V2 G) as (_ & Bf & Gd).
     intros lo hi Lo Hi. unfold lin3x05_pass.secondOcc in Hi|-*. cbv zeta in Hi|-*. rewrite (final_more n0 L' M) in Hi|-*. cbn [lin3f27_fold.rowsGrow] in Hi.
     apply (lin3xi2_link.link_gone 10 (d2 k) _ _ _ _ (f,3)).
     * apply Gd;[exact Nf|change (dP (d2 k)) with (Pnx (upperP k));cbn [length];clear - Lo;lia|change (dP (d2 k)) with (Pnx (upperP k));clear - Hi;lia].
     * rewrite Bf. apply lin3xs4_rows.link_nil.
Qed.
(* row two unpaid at 0 mod 4: lin3xs4_tails.zero_rows without threeOK *)
Theorem zero_rows_free f X U2 U3 U4 us : lin3e83_law.pK k=X -> Z.of_nat (horizonX k)=U2 -> lin3xi2_spent.zeroTwo k -> lin3w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 lin3w48_c_w12_level.fronts U4 us z=F1 -> RowsOK n0 z f (lin3xi2_face.rowsZ k z).
Proof.
 intros EX E2 Sp Rs Fl. pose proof k7 as K. destruct (lin3xi2_face.third_cut k z X U2 U3 U4 us K Kz EX E2 Rs) as (Yh & _).
 split;[exact (lin3xi2_face.rowsZ_len k z)|]. split;[exact (lin3xi2_face.grow_rowsZ n z Kz Z1 (proj1 (proj2 Sp)) Yh)|].
 exists 3. intros lo hi Lo Hi. exact (lin3exv_link.link_rowsZS k z X U2 U3 U4 us f lo hi K Kz EX E2 Sp Rs (lin3exv_dates.three_total k K Sp) Fl Lo Hi).
Qed.
End Four.
