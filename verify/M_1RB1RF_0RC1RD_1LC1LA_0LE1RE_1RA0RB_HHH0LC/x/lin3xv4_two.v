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

From L3 Require lin3xv4_visit lin3xv4_link lin3xv4_state lin3xt2_prod lin3xv4_prod lin3xs4_roots lin3xi2_seed lin3e786_rear lin3e786_clock lin3e653_start lin3e437_six lin3e554_source lin3e729_inner lin3xu8_entry lin3xu8_pass lin3xu0_arr lin3xu0_state lin3xu0_row lin3e786_ready lin3e668_law lin3e671_law lin3e570_row.
From L3 Require Import lin3xt2_prod.
(* lin3xv4_two (stage lin3xv4): ROW TWO LEANS ON ITS WAY TO THE ROOT.
   lean_two  : from row two's turn (beforeTwo, any runs R above) the climber leans (lin3xv4_visit.lean_visit, the clock of the root's arrival) and stands before the root with rear leanRow .. R;
               lin3xi2_seed.atRootB, so every root law stated for any second row (lin3xs4_roots.RootLawB: First, Extra, Void) applies.
   entry_lean: EntryL for the rows (row two Lean, rows three and up any list the entry passes: lin3xu8_entry.Pass). *)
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
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation RowsOK := lin3xs4_product.RowsOK.
Local Notation topOK := lin3xs4_product.topOK.
Local Notation walkM := lin3xv4_link.walkB.
Section Product.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).

Local Notation Lean := lin3xv4_state.Lean.
Theorem lean_two R c : 7<=k -> lin3xv4_state.LeanF k 0 -> lin3e729_inner.beforeTwo n R c ->
 exists dst,c -[tm]->+ dst /\ lin3xi2_seed.atRootB n (lin3xv4_state.erowB k 0 false Lean R) dst.
Proof.
 intros K Lf (z0 & Start & Row). pose proof (lin3e671_law.root_date k K) as F.
 pose proof (proj1 (lin3e668_law.final_bounds k C K F)) as J. pose proof (lin3e653_start.computed_second k K) as X.
 destruct (lin3e786_ready.second_ready k (lin3e653_start.horizonX k) (lin3e668_law.finalCall C) K X J) as [Stop Ready].
 pose proof Lf as (Jm & Bg & _ & _ & _ & Last).
 pose proof (lin3xv4_state.lean_date k 0 K ltac:(lia) (lin3xu0_row.rM k 0) Lf (le_n _) Last) as Ld.
 pose proof (lin3xv4_link.band _ _ _ _ _ Ld) as Bd. pose proof (lin3xv4_link.even_over _ _ _ _ _ Ld) as Ev.
 assert (Ov:(dM (lin3xu0_row.rD k 0)<lin3e570_row.rowPrice (lin3xu0_row.rD k 0) (lin3xu0_row.rR k 0) (lin3xu0_row.rU k 0))%Z) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Ld))))))).
 set (m:=lin3e668_law.finalCall C) in *. set (x:=lin3e653_start.horizonX k) in *.
 change (lin3xu0_row.rD k 0) with (lin3e437_six.secondD k) in *. change (lin3xu0_row.rR k 0) with (lin3e554_source.initialUpper k) in *. change (lin3xu0_row.rU k 0) with x in *. change (lin3xu0_row.rM k 0) with (S m) in *.
 assert (Begin:lin3e786_clock.endClock n C c R x z0 c).
 { unfold lin3e786_clock.endClock. cbv zeta. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 destruct (lin3xv4_visit.lean_visit (lin3e786_clock.endClock n C c) _ _ 1 x (S m) R z0 c (lin3e786_clock.end_flexible _ _ _) (lin3e786_clock.end_walking _ _ _ K F) ltac:(lia) Ready Ov Bd Ev ltac:(lia) Begin Row) as (dst & _ & Out).
 unfold lin3e786_clock.endClock in Out. cbv zeta in Out. fold m in Out. rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. destruct Out as (Run & At).
 exists dst. split;[exact Run|]. split;[exact At|]. split;[|exact Logic.I].
 exact (lin3e786_rear.low_rear k C _ K F (proj2 Bd)).
Qed.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Theorem entry_lean R tl B : lin3xv4_state.LeanF k 0 -> lin3xu8_entry.Pass n0 z tl -> lin3xs4_roots.RootLawB n0 R -> (forall X,B X=lin3xv4_state.erowB k 0 false Lean (rowsRuns tl X)) ->
 lin3xv4_prod.EntryL n0 z (ofOld n0 R) B.
Proof.
 intros Lf Ps Rl Eb src Start Nx. destruct (lin3xu8_entry.two_gen n0 z Kz Z1 Zb tl src Ps Nx) as (mid & X & R1 & Top & Bt).
 destruct (lean_two _ mid ltac:(lia) Lf Bt) as (root & R2 & At). destruct (Rl _ root At) as (c & R3 & Site).
 exists c,X. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 R2) R3)|]. split;[exact Top|]. rewrite Eb. exact Site.
Qed.
End Product.
