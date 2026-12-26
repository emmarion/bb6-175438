(* lin3xs6_z_x20_cross: lin3x20_cross WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x20_cross. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e41_tow lin3e584_row lin3e714_train lin3xs6_z_e714_train lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h15_e504_hist lin3h92_meter lin3i42_low lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3v20_lfour lin3w03_size lin3xs6_z_w03_size lin3w10_line lin3xs6_z_w10_line lin3x07_lend lin3xs6_z_x07_lend lin3x07_step lin3xs6_z_x07_step lin3x14_guard lin3xs6_z_x14_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e223_place.
From L3 Require Import lin3x20_cross.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation QLn n := (lin3h92_meter.lastTurnL (level n)).
Local Open Scope nat_scope.
Theorem line_rows_fourG n z CR (v0:lin3e257_budget.fields) (ws:list lin3f27_fold.rowD) (Rows:list lin3f27_fold.rowD->Prop) fs f0 bb :
 let d0:=lin3e257_measured.lowD (level n) 3 in let r0:=@lin3h15_e504_hist.due true (level n) 0 in let up:=upperP (level n) in
 level n=z+7 -> lin3xs6_z_w10_line.sizesFour n z CR ->
 lin3f27_fold.rowsGrow ws+lin3f27_link.rowGrow d0 r0 CR (S (QLn n))<=8*dP (lin3e584_row.profile (level n) (S z)) ->
 (forall wz,Rows wz -> wz=ws) -> length ws=3+z -> lin3xs6_z_x07_lend.frontV v0=f0 ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx up) f0 ws fs -> List.last fs f0=(lin3f27_link.F1,bb) -> lin3xs6_z_w10_line.rootGuardFour n z CR v0 ->
 lin3xs6_z_x07_step.lineRowsV n CR v0 (S (QLn n)) z lin3f27_link.F1 (lin3v20_lfour.qeFour n) Rows.
Proof.
 intros d0 r0 up K N G Sh Len Fr Free Last (Rg & Pos). unfold lin3xs6_z_x07_step.lineRowsV. cbv zeta. intros wz M. rewrite (Sh wz M). clear wz M Sh.
 pose proof (lin3xs6_z_w10_line.floor_line n z CR K N) as Fl. pose proof (lin3xs6_z_w10_line.high_line n z CR ws K N G) as (Hh & Hc). pose proof (lin3w10_line.low_line n z CR K N) as Lw.
 destruct N as (_ & _ & _ & _ & _ & Late). fold d0 r0 up in Rg,Pos,Hh,Hc,Lw |- *.
 assert (Lo:Z.to_nat (10+Z.of_nat (length ws)-536870912)+(lin3f27_fold.liftP (length ws) (Pnx up)+39)<=lin3v20_lfour.qeFour n-(2*(3+z)+1)).
 { rewrite Len. unfold up. rewrite (lin3i48_shape.scale_top (level n) z). revert Fl. generalize (dP (lin3e584_row.profile (level n) (S z))) (lin3v20_lfour.qeFour n). clear. intros. lia. }
 assert (Hi:lin3v20_lfour.qeFour n+lin3f27_link.rowGrow d0 r0 CR (S (QLn n))+lin3f27_fold.rowsGrow ws+4<=lin3e714_train.limit (Pnx up)).
 { pose proof (lin3i49_form.limit_mono up (Pnx up) ltac:(clear;unfold Pnx;generalize up;intro;lia)) as Lm. revert Hc Lm.
   generalize (lin3v20_lfour.qeFour n) (lin3e714_train.limit up) (lin3e714_train.limit (Pnx up)) (lin3f27_fold.rowsGrow ws) (lin3f27_link.rowGrow d0 r0 CR (S (QLn n))). clear. intros. lia. }
 destruct (lin3xs6_z_x14_guard.rows_all_two ws fs 10 (Pnx up) f0 _ _ Free Lo Hi) as (Ro & Rf).
 exists (lin3v20_lfour.qeFour n-(2*(3+z)+1)),(lin3v20_lfour.qeFour n),bb. split;[|split;[exact Len|split]].
 - unfold lin3xs6_z_x07_lend.guardsLV. rewrite Len,Fr.
   split;[exact Late|]. split;[discriminate|].
   split;[revert Fl;generalize (dP (lin3e584_row.profile (level n) (S z))) (lin3v20_lfour.qeFour n);clear;intros;lia|]. split;[exact Rg|]. split;[exact Ro|exact Pos].
 - rewrite Fr,Rf. exact Last.
 - unfold lin3xs6_z_x07_lend.winV. rewrite Len. fold d0 r0 up. intros q' (_ & W2 & W3).
   cbn [lin3f27_fold.rowsGrow] in W2. cbn [lin3i42_low.rowsLowG] in W3. change (dP d0) with up in W3.
   revert Lw Hh W2 W3. generalize (dP (lin3e584_row.profile (level n) (S z))) (lin3v20_lfour.qeFour n) ((S (QLn n)-CR)*(up+3)) (lin3i42_low.rowsLowG ws) (lin3f27_fold.rowsGrow ws) (lin3f27_link.rowGrow d0 r0 CR (S (QLn n))). clear. intros. lia.
Qed.
