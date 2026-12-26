(* lin3ya3_z_xs4_roots: lin3xs4_roots over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e712_rest lin3e716_seed lin3e787_pair lin3e787_shift lin3f01_enter lin3f01_trail.
From L3 Require lin3e259_index lin3e504_hist lin3e584_row lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e714_train lin3e716_iter lin3e720_land lin3e756_wide lin3e786_fields lin3e786_switch lin3e787_seed lin3e787_visit lin3e83_law lin3e9_unit lin3f27_fold lin3f27_link lin3i08_join lin3i22_rear lin3i42_link lin3i48_shape lin3v05_end lin3v10_fold lin3v13_root lin3v15_empty lin3xs6_z_v15_empty lin3xs6_z_v15_faceg lin3xs6_z_v15_root lin3v18_second lin3w23_marker lin3xs6_z_w48_c_z01_wide lin3xs6_z_x01_empty lin3x05_guard lin3x05_pass lin3x47_root lin3xs6_z_x47_root lin3xs6_z_xb7_link lin3ya0_z_xf1_root lin3xh1_guard lin3ya0_z_xh1_root lin3xi2_rear lin3xi2_seed lin3ya3_z_xs4_parts lin3xs4_product lin3ya3_z_xs4_product lin3xs4_stop lin3ya3_z_xs4_stop.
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
From L3 Require Import lin3xs4_roots.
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
Local Notation vis := lin3ya3_z_xs4_parts.Vis.
Local Notation RootLaw := lin3ya3_z_xs4_parts.RootLaw.
Local Transparent lin3e787_visit.lastRear lin3e787_seed.seedAt lin3xi2_rear.lastRearB lin3xi2_seed.seedB lin3v15_empty.emptySlot.
Section Roots.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Definition firstR (f:lin3f27_link.front) : rootD := mkRoot C (mk2 C) None (slots k C) f.
Definition extraR (f:lin3f27_link.front) : rootD := mkRoot (S C) (mk2 C) (Some (lin3x47_root.fullPay k)) (slots k C) f.
Definition voidR (f:lin3f27_link.front) : rootD := mkRoot (S C) (S (mk2 C)) None (lin3v15_empty.emptySlot k) f.
Definition occR (f:lin3f27_link.front) : rootD := mkRoot (S C) (mk2 (S C)) None (slots k (S C)) f.
Hypothesis Kz : k=z+7.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Lemma markQ : 0<wideMarker d r q. Proof. exact (lin3w23_marker.last_marker k k7 P64). Qed.
Theorem first_root f mm : lin3e695_law.rootFirst k C -> botG (FE,3) (slots k C)=(f,3) -> vis n0 mm -> RootOK n0 mm (firstR f).
Proof.
 intros F Fr V. destruct (lin3v13_root.root_layersV k k7 markQ F) as (Cq & _).
 split;[split;[cbn;clear;lia|intro X;exfalso;exact (X eq_refl)]|]. split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half C)|]. split;[exact Fr|]. split;[exact I|].
 intros fr lo hi Nf Lo Hi. rewrite <-(lin3i08_join.root_scale k) in Lo,Hi. destruct V as [->|(-> & Pos)].
 - exact (proj2 (lin3xs6_z_v15_root.root_guard_any k fr lo hi k7 F Big markQ Nf Lo Hi)).
 - exact (proj2 (lin3xs6_z_w48_c_z01_wide.first_guard2 k fr lo hi k7 F Big markQ Pos Nf Lo Hi)).
Qed.
Theorem extra_root f mm : ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> botG (FE,3) (slots k C)=(f,3) -> vis n0 mm -> RootOK n0 mm (extraR f).
Proof.
 intros NF Fu Fr V. destruct (lin3x47_root.full_layers k k7 markQ NF Fu) as (Cq & _).
 split;[split;[cbn;clear;lia|intros _;reflexivity]|]. split;[exact Cq|].
 split;[cbn [lin3xs4_product.rU lin3xs4_product.rH extraR];refine (Nat.le_trans _ _ _ (lin3v10_fold.marker_half C) _);apply Nat.add_le_mono_r;apply Nat.Div0.div_le_mono;clear;lia|]. split;[exact Fr|]. split.
 { intros y Y. rewrite <-(lin3i08_join.root_scale k) in Y|-*. exact (lin3x47_root.full_ends k y k7 NF Fu Y). }
 intros fr lo hi Nf Lo Hi. rewrite <-(lin3i08_join.root_scale k) in Lo,Hi. destruct V as [->|(-> & Pos)].
 - exact (proj2 (proj2 (lin3xs6_z_x47_root.full_guardV k fr lo hi k7 NF Fu Big markQ Nf Lo Hi))).
 - exact (proj2 (proj2 (lin3ya0_z_xf1_root.full_guard2 k fr lo hi k7 NF Fu Big markQ Pos Nf Lo Hi))).
Qed.
Theorem void_root f mm : lin3e670_initial.rootEmpty k C -> botG (FE,3) (lin3v15_empty.emptySlot k)=(f,3) -> vis n0 mm -> RootOK n0 mm (voidR f).
Proof.
 intros E Fr V. destruct (lin3v15_empty.empty_layers k k7 markQ E) as (Cq & _).
 assert (Hh:S (mk2 C)<=S C/2+1).
 { destruct E as [Ev _]. rewrite (lin3v15_empty.mk_even C Ev). pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (S C) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)). clear - H H0 H1 Ev. lia. }
 split;[split;[cbn;clear;lia|intro X;exfalso;exact (X eq_refl)]|]. split;[exact Cq|]. split;[exact Hh|]. split;[exact Fr|]. split;[exact I|].
 intros fr lo hi Nf Lo Hi. rewrite <-(lin3i08_join.root_scale k) in Lo,Hi. destruct V as [->|(-> & Pos)].
 - exact (proj1 (proj2 (proj2 (lin3xs6_z_v15_empty.empty_guard k fr lo hi k7 E Big markQ Nf Lo Hi)))).
 - exact (proj1 (proj2 (proj2 (lin3xs6_z_x01_empty.empty_guard2 k fr lo hi k7 E Big Pos Nf Lo Hi)))).
Qed.
Definition occFront (f:lin3f27_link.front) : Prop := C mod 4=1 /\ f=F1 \/ C mod 4=3 /\ f=FE.
Theorem occ_root f mm : C mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (dP d))%Z -> (2*lin3x05_guard.contact k<=11*4^Z.of_nat P)%Z -> occFront f ->
 (mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q) /\ (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z)) -> RootOK n0 mm (occR f).
Proof.
 intros Od XA X5 Ff V. destruct (lin3x05_guard.occ_layers k k7 markQ Od XA) as (Cq & _).
 destruct (lin3xh1_guard.slots_w k k7 ltac:(clear - Big;lia) Od X5) as (_ & Sl).
 assert (Fr:botG (FE,3) (slots k (S C))=(f,3)).
 { destruct Ff as [(M & ->)|(M & ->)],Sl as [(M' & E)|(M' & E)];try exact E;exfalso;rewrite M in M';discriminate M'. }
 split;[split;[cbn;clear;lia|intro X;exfalso;exact (X eq_refl)]|]. split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half (S C))|]. split;[exact Fr|]. split;[exact I|].
 intros fr lo hi Nf Lo Hi. rewrite <-(lin3i08_join.root_scale k) in Lo,Hi. destruct V as [->|(-> & Pos & X4)].
 - exact (proj1 (proj2 (proj2 (lin3ya0_z_xh1_root.guard_w k fr lo hi k7 Od XA X5 Big markQ Nf Lo Hi)))).
 - exact (proj2 (proj2 (lin3ya0_z_xf1_root.occ_guard2A k fr lo hi k7 Od XA X4 Big Pos Nf Lo Hi))).
Qed.
End Roots.
