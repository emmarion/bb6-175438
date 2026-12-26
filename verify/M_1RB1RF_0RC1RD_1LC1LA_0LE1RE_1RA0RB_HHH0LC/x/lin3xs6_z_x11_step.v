(* lin3xs6_z_x11_step: lin3x11_step WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x11_step. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e267_law lin3e272_lift lin3e395_band lin3e41_tow lin3e584_row lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f85_top lin3xs6_z_f85_top lin3i22_rear lin3i25_band lin3i31_cert lin3i42_end lin3i44_tape lin3xs6_z_i44_tape lin3r_rules lin3v05_band lin3v05_end lin3v11_zone lin3xs6_z_v11_zone lin3v17_lend lin3xs6_z_v17_lend lin3v17_line lin3v17_lopen lin3v17_lsize lin3xs6_z_v17_lsize lin3v19_floor lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3w09_root lin3x06_base lin3x06_line lin3x06_step lin3x11_mid.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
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
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3x11_step.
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
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation profile := lin3e584_row.profile.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth ka) (ka+9) 0 (lin3e267_law.target ka 1)).
Local Notation open_next := lin3x06_step.open_next.
Definition sweepOK (n m z:nat) (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let T:=dP (profile (level n) (S z)) in
 forall (FbN:N) ws l P0 zn (R:list run) (c:Q*tape),
 let wz:=ws++lin3i42_end.tieRows l zn in
 lin3w09_root.callEnd n m FbN ws (runsZ P0 zn R) c -> lin3i42_end.presentAll P0 l zn -> RowsP wz ->
 length wz=3+z /\ exists (dst:Q*tape) q' bb,c -[tm]->* dst /\ 2*T<=q'<=16*T /\ lin3xs6_z_i44_tape.atGM (lin3e395_band.initial_width (S n) FbN) (S n) (10+Z.of_nat (length wz)) (lin3f27_fold.liftP (length wz) (Pnx (upperP (level n))))
   (lin3f27_link.F1,bb) q' (runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) zn) R) dst.
