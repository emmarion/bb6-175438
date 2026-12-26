(* lin3ya3_z_xs4_rows: lin3xs4_rows over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e712_rest lin3e716_seed lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail.
From L3 Require lin3e259_index lin3e437_six lin3e554_source lin3e584_row lin3e653_start lin3e668_law lin3e671_law lin3e714_train lin3e716_iter lin3e720_land lin3e756_wide lin3e786_fields lin3e786_switch lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3i03_meter lin3i08_ten lin3i22_rear lin3i42_link lin3i42_low lin3i48_shape lin3v05_end lin3xs6_z_v13_link lin3xs6_z_v15_faceg lin3v18_second lin3xs6_z_w12_guards lin3w12_rowg lin3w24_tight lin3xs6_z_w35_link lin3xs6_z_w35_second lin3w48_c_w12_level lin3x05_pass lin3xs6_z_xb7_link lin3xs6_z_xe2_num lin3xs6_z_xi2_link lin3ya3_z_xs4_parts lin3xs4_product lin3ya3_z_xs4_product lin3xs4_stop lin3ya3_z_xs4_stop.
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
From L3 Require Import lin3xs4_rows.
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
Theorem link_tight mg d r u m v f f1 fl lo hi ws :
 lin3xs6_z_v13_link.rowGuardV mg d r u (u/2) m v f (lo+2*length ws) hi -> u<m -> botG (FE,3) v=f1 ->
 linkOK (mg+1)%Z (Pnx (dP d)) f1 fl lo (hi+rowGrow d r u m) ws -> linkOK mg (dP d) f fl lo hi ((d,r,u,m,v)::ws).
Proof.
 intros G Um Ev Rest q s Q H. cbn [length] in Q.
 destruct (lin3xs6_z_w35_link.row_linkV_lo mg d r u m v f _ hi q s G Um ltac:(lia) H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
 rewrite Ev in M1.
 destruct (Rest q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
 exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [length lin3f27_fold.liftP lin3f27_fold.rowsGrow lin3f27_fold.rowsRuns lin3i42_low.rowsLowG].
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (mg+Z.of_nat (S (length ws)))%Z with (mg+1+Z.of_nat (length ws))%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D1,D2. reflexivity.
Qed.
Lemma link_nil mg P f lo hi : linkOK mg P f f lo hi [].
Proof. exact (lin3xs6_z_xb7_link.link_rows mg P f lo hi [] I). Qed.
Section Rows.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem second_law U2 f2 w2 : secondIs k U2 f2 w2 -> SecondLaw n0 C w2.
Proof.
 intros (E2 & S2 & _ & _ & _ & [(-> & Tl)|(-> & Tl & Ok)]);(split;[exact S2|]);intro U.
 - exact (lin3i08_ten.second_row k C U Tl (lin3v18_second.horizon_final k k7)).
 - exact (lin3v18_second.second_low k C U eq_refl Tl (lin3v18_second.horizon_final k k7) Ok).
Qed.
Theorem second_ok_free f w2 f2 : (let '(d,_,_,_,_):=w2 in dP d=Pnx P) -> 16*rowsGrow [w2]<=16*rowsGrow [secondRow k]+T -> freeAt 10 w2 (f,3) (f2,3) -> SecondOK n0 z f w2 f2.
Proof.
 destruct w2 as [[[[d r] u] m] v]. intros Ed Gr (Fa & Fb). split;[exact Gr|]. intros lo hi Lo Hi. cbn [lin3f27_fold.rowsGrow] in Hi. rewrite <-Ed in Lo,Hi|-*.
 apply (lin3xs6_z_xi2_link.link_cons 10 d r u m v (f,3) (f2,3)).
 - apply Fa;[cbn [length];clear - Lo;lia|clear - Hi;lia].
 - exact Fb.
 - apply link_nil.
Qed.
Theorem second_ok f U2 f2 w2 : secondIs k U2 f2 w2 -> SecondOK n0 z f w2 f2.
Proof. intros (_ & _ & Ed & Gr & Fr & _). apply second_ok_free;[exact Ed|exact (Nat.le_trans _ _ _ (Nat.mul_le_mono_l _ _ 16 Gr) (Nat.le_add_r _ _))|exact (Fr f)]. Qed.
Theorem second_ok_tight f U2 : Z.of_nat (horizonX k)=U2 -> (2*(8*Z.of_nat k+64)<=U2)%Z -> 5<=S (finalK k-horizonX k) -> lin3w24_tight.endsPaid k C ->
 SecondOK n0 z f (secondRow k) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U2)).
Proof.
 intros V2 B2 J5 Ends. split;[apply Nat.le_add_r|]. pose proof k7 as K.
 destruct (lin3w48_c_w12_level.slot_at (horizonX k) U2 V2 ltac:(clear - B2 V2;lia)) as (S3 & Es).
 destruct (lin3xs6_z_w35_second.second_tight k 10%Z f _ _ K ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia)
   ltac:(clear - B2 V2;lia) ltac:(clear - J5;lia) S3 Es Ends) as (G2 & F2).
 intros lo hi Lo Hi. unfold secondRow. cbv zeta. cbn [lin3f27_fold.rowsGrow] in Hi. unfold secondRow in Hi. cbv zeta in Hi.
 apply (link_tight 10 (d2 k) (r2 k) (horizonX k) (S (finalK k)) _ (f,3) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U2),3)).
 - apply G2;[cbn [length];change (dP (d2 k)) with (Pnx P);clear - Lo;lia|change (dP (d2 k)) with (Pnx P);clear - Hi;lia].
 - clear - J5. lia.
 - exact F2.
 - apply link_nil.
Qed.
End Rows.
