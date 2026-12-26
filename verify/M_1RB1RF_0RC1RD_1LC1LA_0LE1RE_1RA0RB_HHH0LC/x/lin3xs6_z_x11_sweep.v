(* lin3xs6_z_x11_sweep: lin3x11_sweep WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x11_sweep. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e395_band lin3e41_tow lin3e525_tick lin3e573_order lin3e584_row lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e729_slots lin3e9_unit lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3i42_end lin3i42_low lin3r_rules lin3v11_tierows lin3xs6_z_v11_tierows lin3w09_root lin3x07_lend lin3xs6_z_x07_lend lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site lin3x08_plug lin3xs6_z_x08_plug lin3x10_good lin3x10_mergeroot lin3x11_guard lin3xs6_z_x11_guard lin3x11_rowm lin3xs6_z_x11_rowm lin3x11_step lin3xs6_z_x11_step.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e525_tick lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e525_tick.
Import ListNotations.
From L3 Require Import lin3e223_place.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3x11_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn rearAfter lin3e716_seed.rootSeed.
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
Local Transparent upperP.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation up n := (upperP (level n)).
Local Notation QLn n := (lin3h92_meter.lastTurnL (level n)).
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation missV n m := (lin3e259_index.markerAt 2 (4*m+13),lin3e525_tick.sixGap (up n),@None N,@None N).
Definition missRows (n m z qe:nat) (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let T:=dP (lin3e584_row.profile (level n) (S z)) in let gr:=rowGrow (low n) (seed n) (4*m+14) (S (QLn n)) in
 forall wz,RowsP wz -> exists lo hi bb,
  length wz=3+z /\ lo+2*length wz+1<=qe<=hi /\ Pnx (up n)+39<=lo+2*length wz+1 /\ hi+gr+3<=lin3e714_train.limit (up n) /\
  lin3xs6_z_v11_tierows.rowsOKG2 10 (Pnx (up n)) (F1,3) lo (hi+gr) wz /\ lin3v11_tierows.rowsFrontG2 (F1,3) wz=(F1,bb) /\
  (forall q',qe<=q'+2*length wz+1 -> q'<=qe+gr+lin3f27_fold.rowsGrow wz ->
    qe+(S (QLn n)-(4*m+14))*(up n+3)+lin3i42_low.rowsLowG wz<=q'+2*length wz+1 -> 2*T<=q'<=16*T).
