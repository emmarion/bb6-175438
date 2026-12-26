(* lin3ya0_z_xq3_edge: lin3xq3_edge, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xi2_step lin3xs6_z_xi2_step lin3ya0_z_xi2_step lin3xi2_face lin3ya0_z_xi2_face lin3xi2_site lin3xi2_spent lin3xs6_z_xi2_spent lin3xi2_visit lin3v17_cstep lin3i30_ice lin3ex4_root lin3ya0_z_ex4_root.
From L3 Require lin3xi2_face lin3ya0_z_xi2_face lin3e774_inside lin3e729_inner lin3xi2_visit lin3xi2_seed lin3xi2_rear lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xs6_z_xi2_spent lin3xi2_num lin3ya0_z_xi2_num lin3xi2_link lin3xs6_z_xi2_link lin3xi2_gone lin3ya0_z_xi2_gone lin3xb7_link lin3xs6_z_xb7_link lin3v18_facew lin3xs6_z_v18_facew lin3w03_size lin3xs6_z_w03_size lin3w11_size lin3xs6_z_w11_size lin3w12_guards lin3xs6_z_w12_guards lin3w12_rowg lin3xs6_z_w12_rowg lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3ex4_root lin3ya0_z_ex4_root lin3ex4_pass lin3xs6_z_ex4_pass lin3f34_rows lin3i49_final lin3i49_form lin3xs6_z_i49_form lin3v05_step lin3v06_coarse lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_land lin3e756_wide lin3e769_width lin3e785_join lin3e786_switch lin3e787_site lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f49_tail lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3i48_level lin3i48_shape lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_grow lin3v08_fold lin3xs6_z_v08_fold lin3v10_fold lin3v11_rear lin3xs6_z_v11_rear lin3v11_tielevel lin3xs6_z_v11_tielevel lin3v13_link lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v13_scan lin3v14_face lin3xs6_z_v14_face lin3v15_empty lin3xs6_z_v15_empty lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_root lin3xs6_z_v15_root lin3v18_second.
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
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xq3_edge.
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
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation zeroTwo := lin3xi2_spent.zeroTwo.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation restT := lin3ya0_z_w48_c_w17_rest.restT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation rowsZ := lin3xi2_face.rowsZ.
Local Notation lastRearB := lin3xi2_rear.lastRearB.
Local Notation WkI := lin3v17_cstep.WkI.
Section Step.
Variables (n0 z:nat) (src:Q*tape) (X U2 U3 U4:Z) (us:list Z).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis EX : lin3e83_law.pK k=X.
Hypothesis E2 : Z.of_nat (horizonX k)=U2.
Hypothesis Sp : zeroTwo k.
Hypothesis Tp : lin3e774_inside.trainPrice (lin3e437_six.secondD k) (lin3e570_row.rowPrice (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (horizonX k)).
Hypothesis Rs : restT k z X U2 U3 U4 us=true.
Hypothesis First : lin3e695_law.rootFirst k C.
Lemma K7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem zero_edge w (R:list run) (c:Q*tape) :
 lin3e729_inner.beforeTwo n (rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R)) c ->
 exists edge,c -[tm]->+ edge /\ lin3xi2_site.siteB n (rowsRuns (rowsZ k z) (runsZ T w R)) edge.
Proof.
 intro Bt.
 pose proof K7 as K.
 destruct (lin3ya0_z_xi2_face.third_cut k z X U2 U3 U4 us K Kz EX E2 Rs) as (Yh & Cut).
 pose proof Sp as (M4 & Xm & Bx & Toll & _ & _ & _ & _ & C5). cbv zeta in *.
 set (A:=rowsRuns (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R)).
 assert (Row:rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R)=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (thirdLength (horizonX k)) A).
 { rewrite (lin3i48_shape.retry_row _ _ _ _ A);[reflexivity|]. right. destruct Cut as [E|P];[exfalso;clear - E Yh;lia|exact P]. }
 rewrite Row in Bt. clear Row.
 destruct (lin3xi2_visit.two_arrival n C A c K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 ltac:(clear - Bx;lia)) ltac:(assert (3<=4^Z.of_nat (dP (lin3e437_six.secondD k)))%Z by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP (lin3e437_six.secondD k)))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia);clear - C5 H;lia) Tp Toll Yh Bt)
   as ((mid & Run1 & Ar) & Re).
 unfold A in Ar,Re. rewrite (lin3xi2_face.extra_rows k z T w R Sp Cut) in Ar,Re.
 set (B:=rowsRuns (rowsZ k z) (runsZ T w R)) in *.
 destruct (lin3xi2_site.root_siteB n B mid K (or_introl First) (conj Ar (conj Re Logic.I))) as (edge & Run2 & Site).
 exists edge. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Site].
Qed.
Hypothesis Nx : nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src.
Theorem zero_arrive : exists t u r w R edge,WkI n z t u /\ lin3f49_tail.tenFull k z 0 w /\ lin3f29_tail.stableTail t u r k z R /\
 src -[tm]->+ edge /\ lin3xi2_site.siteB n (rowsRuns (rowsZ k z) (runsZ T w R)) edge.
Proof.
 pose proof K7 as K.
 destruct (lin3ya0_z_ex4_root.rest_shape n0 z X U2 U3 U4 us Kz EX E2 Rs) as (X3 & T3 & F4 & Ab).
 pose proof (lin3ya0_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K Kz EX E2 Rs) as EP.
 destruct Nx as [(b & v & T0 & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner) by (unfold lin3e769_width.outputRoute;destruct z as [|z'];[lia|reflexivity]).
   rewrite Zo in W.
   destruct (lin3f49_tail.entry_return_v n b v _ _ z Inner src W EP) as (c & R & U & site & mid & P & _ & _ & _ & _ & Data & Move & Bt).
   destruct (lin3i48_shape.info_shape k b v _ z R U Kz X3 T3 F4 Ab Data) as (w & Full & St & EU). rewrite EU in Bt.
   destruct (zero_edge w R mid Bt) as (edge & Go & Site).
   exists b,v. eexists. exists w,R,edge. split;[left;exact Bv|]. split;[exact Full|]. split;[exact St|]. split;[|exact Site].
   exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Move) Go).
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (lin3i14_f49_tail.entry_return_v n true u _ _ z Inner src W EP') as (c & R & U & site & mid & P & _ & _ & _ & _ & Data & Move & Bt).
   destruct (lin3i48_level.info_shape_ice k u _ z R U Kz X3 T3 F4 Ab Data) as (w & Full & St & EU). rewrite EU in Bt.
   destruct (zero_edge w R mid Bt) as (edge & Go & Site).
   pose proof (lin3i30_ice.ice_stable_orig u _ k z R (lin3i30_ice.ice_positive _ _ _ _ _ _ W) Kz St) as St0.
   exists true,(S u). eexists. exists w,R,edge. split;[right;split;[reflexivity|exists u;split;[reflexivity|exact Af]]|]. split;[exact Full|]. split;[exact St0|]. split;[|exact Site].
   exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Move) Go).
Qed.
End Step.
End WidthS.
