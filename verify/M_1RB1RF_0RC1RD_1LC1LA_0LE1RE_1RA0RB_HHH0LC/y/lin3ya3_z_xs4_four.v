(* lin3ya3_z_xs4_four: lin3xs4_four over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e712_rest lin3e716_seed lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail lin3x05_guard.
From L3 Require lin3e259_index lin3e437_six lin3e554_source lin3e584_row lin3e653_start lin3e668_law lin3e671_law lin3e714_train lin3e716_iter lin3e720_land lin3e756_wide lin3e786_fields lin3e786_switch lin3e83_law lin3f27_fold lin3f27_link lin3i22_rear lin3i42_link lin3i48_shape lin3v05_end lin3xs6_z_v15_faceg lin3v18_second lin3xs6_z_w12_guards lin3w12_rowg lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3ya0_z_w48_c_w17_rest lin3x05_pass lin3xs6_z_xb7_link lin3xs6_z_xe2_num lin3xi2_face lin3ya0_z_xi2_face lin3xs6_z_xi2_link lin3xi2_spent lin3ya3_z_xs4_parts lin3xs4_product lin3ya3_z_xs4_product lin3xs4_stop lin3ya3_z_xs4_stop.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
From L3 Require Import lin3e670_initial lin3e695_law.
From L3 Require Import lin3e699_guard.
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
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
From L3 Require lin3xs4_rows lin3ya3_z_xs4_rows lin3ya3_z_xs4_fourA lin3exv_dates lin3ya3_z_exv_two lin3ya3_z_exv_link lin3xi2_face lin3ya0_z_xi2_face.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xs4_four.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3xs6_z_v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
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
Local Notation linkOK := lin3xs6_z_xb7_link.linkOK.
Local Notation atRoot := lin3e786_fields.atRoot.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation rootD := lin3xs4_product.rootD.
Local Notation mkRoot := lin3xs4_product.mkRoot.
Local Notation rF := lin3xs4_product.rF.
Local Notation rearOf := lin3ya3_z_xs4_product.rearOf.
Local Notation RootOK := lin3ya3_z_xs4_product.RootOK.
Local Notation EntryOK := lin3ya3_z_xs4_product.EntryOK.
Local Notation RowsOK := lin3ya3_z_xs4_product.RowsOK.
Local Notation topOK := lin3ya3_z_xs4_product.topOK.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation secondRow := lin3i48_shape.secondRow.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation slots := lin3e720_land.slots.
Local Notation SecondLaw := lin3ya3_z_xs4_parts.SecondLaw.
Local Notation SecondOK := (lin3ya3_z_xs4_parts.SecondOK).
Local Notation secondIs := lin3xs6_z_xe2_num.secondIs.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation d2 := lin3e437_six.secondD.
Local Notation r2 := lin3e554_source.initialUpper.
Local Notation freeAt := lin3xs6_z_w12_guards.freeAt.
Local Notation secondToll := lin3e786_switch.secondToll.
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
Theorem second_ok_occ f X F U2 : f<>FV -> 20<=C -> C mod 4=3 -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F -> Z.of_nat (horizonX k)=U2 ->
 lin3ya0_z_w48_c_w12_level.cutT k 0 U2 (F+1) X=true -> lin3w48_c_w12_level.bigT k U2=true -> SecondOK n0 z f (secondOcc k) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U2)).
Proof.
 intros Nf L M X4 EX EF V2 Lv B2. assert (L':12<=C) by (clear - L;lia). assert (Gw:16*rowsGrow [secondOcc k]<=16*rowsGrow [secondRow k]+dP (profile k (S z))).
 { unfold lin3x05_pass.secondOcc,secondRow. cbv zeta. rewrite (final_more n0 L' M). eapply grow_more;[exact Kz|exact Z1|exact (lin3v18_second.horizon_final k k7)|reflexivity]. }
 destruct (lin3exv_dates.two_total k k7 M L X4) as [Sv|G].
   + pose proof (lin3ya3_z_exv_two.row_twoS k X F U2 k7 EX V2 EF Lv B2 Sv f) as R2.
     eapply lin3ya3_z_xs4_rows.second_ok_free;[reflexivity|exact Gw|]. unfold lin3x05_pass.secondOcc. cbv zeta. rewrite (final_more n0 L' M). exact R2.
   + split;[exact Gw|].
     destruct (lin3ya3_z_xs4_fourA.two_spent k X F U2 k7 EX EF Lv B2 V2 G) as (_ & Bf & Gd).
     intros lo hi Lo Hi. unfold lin3x05_pass.secondOcc in Hi|-*. cbv zeta in Hi|-*. rewrite (final_more n0 L' M) in Hi|-*. cbn [lin3f27_fold.rowsGrow] in Hi.
     apply (lin3xs6_z_xi2_link.link_gone 10 (d2 k) _ _ _ _ (f,3)).
     * apply Gd;[exact Nf|change (dP (d2 k)) with (Pnx (upperP k));cbn [length];clear - Lo;lia|change (dP (d2 k)) with (Pnx (upperP k));clear - Hi;lia].
     * rewrite Bf. apply lin3ya3_z_xs4_rows.link_nil.
Qed.
Theorem zero_rows_free f X U2 U3 U4 us : lin3e83_law.pK k=X -> Z.of_nat (horizonX k)=U2 -> lin3xi2_spent.zeroTwo k -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 lin3w48_c_w12_level.fronts U4 us z=F1 -> RowsOK n0 z f (lin3xi2_face.rowsZ k z).
Proof.
 intros EX E2 Sp Rs Fl. pose proof k7 as K. destruct (lin3ya0_z_xi2_face.third_cut k z X U2 U3 U4 us K Kz EX E2 Rs) as (Yh & _).
 split;[exact (lin3xi2_face.rowsZ_len k z)|]. split;[exact (lin3xi2_face.grow_rowsZ n z Kz Z1 (proj1 (proj2 Sp)) Yh)|].
 exists 3. intros lo hi Lo Hi. exact (lin3ya3_z_exv_link.link_rowsZS k z X U2 U3 U4 us f lo hi K Kz EX E2 Sp Rs (lin3exv_dates.three_total k K Sp) Fl Lo Hi).
Qed.
End Four.
End WidthS.
