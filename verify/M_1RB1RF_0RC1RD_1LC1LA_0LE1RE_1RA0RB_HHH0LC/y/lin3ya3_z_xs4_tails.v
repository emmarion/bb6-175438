(* lin3ya3_z_xs4_tails: lin3xs4_tails over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e712_rest lin3e716_seed lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail.
From L3 Require lin3e259_index lin3e41_fin lin3e437_six lin3e554_source lin3e565_tail lin3e570_row lin3e572_depth lin3e572_real lin3e584_row lin3e653_start lin3e668_law lin3e671_law lin3e714_train lin3e716_iter lin3e720_land lin3e756_wide lin3e766_view lin3e768_choose lin3e774_inside lin3e786_fields lin3e786_switch lin3e83_law lin3ya0_z_ex4_root lin3f27_fold lin3f27_link lin3f34_rows lin3i22_rear lin3i42_link lin3i48_level lin3i48_shape lin3i49_rows lin3v05_end lin3xs6_z_v11_tielevel lin3xs6_z_v15_faceg lin3v18_second lin3xs6_z_w03_size lin3xs6_z_w12_guards lin3ya0_z_w48_c_w17_rest lin3x05_pass lin3xs6_z_xb7_link lin3xe2_rows lin3xs6_z_xe2_rows lin3xi2_face lin3ya0_z_xi2_face lin3xi2_spent lin3xi2_visit lin3ya3_z_xs4_parts lin3xs4_product lin3ya3_z_xs4_product lin3xs4_roots lin3xs4_stop lin3ya3_z_xs4_stop.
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
From L3 Require lin3ya0_width.
From L3 Require Import lin3xs4_tails.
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
Local Notation okTail := lin3xe2_rows.okTail.
Local Notation tailX := lin3xe2_rows.tailX.
Local Notation TailLaw := lin3ya3_z_xs4_parts.TailLaw.
Local Notation RestOK := lin3ya3_z_xs4_parts.RestOK.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation zeroTwo := lin3xi2_spent.zeroTwo.
Section Tails.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem rest_ok f2 fs : okTail k z -> lin3xs6_z_w03_size.rowsAll2 11 (Pnx (Pnx P)) (f2,3) (tailX k z) fs -> (forall g,fst (List.last fs g)=F1) -> RestOK n0 z f2 (tailX k z).
Proof.
 intros O A La. pose proof (lin3xe2_rows.tail_len k z) as Len. split;[exact Len|]. split;[exact (lin3xe2_rows.tail_grow k z k7 O)|].
 exists (snd (List.last fs (f2,3))). intros lo hi Lo Hi.
 pose proof (lin3i48_shape.scale_top k z) as St. cbn [Nat.add lin3f27_fold.liftP] in St.
 pose proof (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ lo (hi+rowsGrow (tailX k z)) A ltac:(rewrite Len;cbn [Nat.add lin3f27_fold.liftP];rewrite St;clear -Lo;lia) ltac:(clear - Hi;lia)) as Ok.
 destruct (lin3xs6_z_v11_tielevel.okL2_ok _ _ _ _ _ lo hi _ Ok (le_n _)) as (G & Fr).
 replace (F1,snd (List.last fs (f2,3))) with (List.last fs (f2,3)) by (rewrite <-(La (f2,3)) at 1;destruct (List.last fs (f2,3));reflexivity).
 rewrite <-Fr. exact (lin3xs6_z_xb7_link.link_rows _ _ _ _ _ _ G).
Qed.
Theorem rows_tail f2 f3 fs : lin3xs6_z_w12_guards.freeAt 11 (lin3xe2_rows.row3 k) f2 f3 -> lin3xs6_z_w03_size.rowsAll2 12 (dP (profile k 0)) f3 (lin3xe2_rows.upRows k (S z)) fs ->
 lin3xs6_z_w03_size.rowsAll2 11 (Pnx (Pnx P)) f2 (tailX k z) (f3::fs).
Proof.
 intros B A. unfold tailX. change (Pnx (Pnx P)) with (dP (lin3e41_fin.d4K k 0 0 0)).
 assert (E3:Pnx (dP (lin3e41_fin.d4K k 0 0 0))=dP (profile k 0)) by (rewrite (lin3i49_rows.dp4 k (k-7) ltac:(clear - Kz;lia));reflexivity).
 unfold lin3xe2_rows.row3 in *. destruct (lin3e768_choose.extra k).
 - unfold lin3f34_rows.paidRow in *. cbv zeta in *. refine (lin3xs6_z_xe2_rows.all_cons 11 _ _ _ _ _ f2 f3 _ _ B _). change (11+1)%Z with 12%Z.
   change (dP (lin3e572_depth.desc (lin3e572_real.thirdData k 0))) with (dP (lin3e41_fin.d4K k 0 0 0)). rewrite E3. exact A.
 - refine (lin3xs6_z_xe2_rows.rowX_cons 11 _ _ _ _ f2 f3 _ _ B _). change (11+1)%Z with 12%Z. rewrite E3. exact A.
Qed.
Theorem zero_entry R X U2 U3 U4 us : lin3e83_law.pK k=X -> Z.of_nat (horizonX k)=U2 -> zeroTwo k ->
 lin3e774_inside.trainPrice (lin3e437_six.secondD k) (lin3e570_row.rowPrice (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (horizonX k)) ->
 lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3xs4_roots.RootLawB n0 R -> EntryOK n0 z R (lin3xi2_face.rowsZ k z).
Proof.
 intros EX E2 Sp Tp Rs Z1 Zb Rl src Start Nx. pose proof k7 as K.
 destruct (lin3ya0_z_ex4_root.rest_shape n0 z X U2 U3 U4 us Kz EX E2 Rs) as (X3 & T3 & F4 & Ab).
 assert (Tl:TailLaw n0 z (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)).
 { split;[exact (lin3ya0_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K Kz EX E2 Rs)|]. split.
   - intros t u r0 R0 U I. exact (lin3i48_shape.info_shape k t u r0 z R0 U Kz X3 T3 F4 Ab I).
   - intros u r0 R0 U I. exact (lin3i48_level.info_shape_ice k u r0 z R0 U Kz X3 T3 F4 Ab I). }
 destruct (lin3ya3_z_xs4_parts.to_two n0 z Kz Z1 Zb _ Tl src Nx) as (mid & X0 & R1 & Top & Bt).
 destruct (lin3ya0_z_xi2_face.third_cut k z X U2 U3 U4 us K Kz EX E2 Rs) as (Yh & Cut).
 pose proof Sp as (M4 & Xm & Bx & Toll & _ & _ & _ & _ & C5). cbv zeta in *.
 set (A:=rowsRuns (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) X0).
 assert (Row:rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) X0=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (lin3e653_start.horizonY k) (lin3e565_tail.thirdLength (horizonX k)) A).
 { rewrite (lin3i48_shape.retry_row _ _ _ _ A);[reflexivity|]. right. destruct Cut as [E|Pc];[exfalso;clear - E Yh;lia|exact Pc]. }
 rewrite Row in Bt. clear Row.
 destruct (lin3xi2_visit.two_arrival n C A mid K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 ltac:(clear - Bx;lia)) ltac:(assert (3<=4^Z.of_nat (dP (lin3e437_six.secondD k)))%Z by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP (lin3e437_six.secondD k)))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia);clear - C5 H;lia) Tp Toll Yh Bt)
   as ((m1 & Run1 & Ar) & Re).
 assert (Ex:lin3xi2_visit.extraTwo k (S (finalK k)) A=rowsRuns (lin3xi2_face.rowsZ k z) X0).
 { unfold A,lin3xi2_visit.extraTwo. cbv zeta. rewrite (lin3i48_shape.retry_row _ _ _ _ _ Cut).
   rewrite (lin3f34_rows.extra_row _ _ _ _ _ _ (lin3xi2_spent.mod40 _ (proj1 Sp))). reflexivity. }
 rewrite Ex in Ar,Re.
 destruct (Rl _ m1 (conj Ar (conj Re Logic.I))) as (c & R3 & Site).
 exists c,X0. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 Run1) R3)|]. split;[exact Top|exact Site].
Qed.
End Tails.
End WidthS.
