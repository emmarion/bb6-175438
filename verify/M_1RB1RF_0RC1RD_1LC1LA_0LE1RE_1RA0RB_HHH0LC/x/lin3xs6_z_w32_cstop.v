(* lin3xs6_z_w32_cstop: lin3w32_cstop WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w32_cstop. *)
From L3 Require lin3e221_loop lin3e257_measured lin3e35_kap lin3e504_hist lin3e659_bound lin3e671_law lin3e696_law lin3e699_guard lin3e787_stop lin3f01_guard lin3f18_sweep lin3v19_hbot lin3xs6_z_v19_hbot lin3w32_cthree lin3xs6_z_w32_cthree lin3x04_stop lin3xs6_z_x04_stop.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e696_law lin3e671_law lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_guard.
From L3 Require Import lin3f01_guard lin3e659_bound lin3e504_hist lin3e696_law lin3f18_sweep.
From L3 Require Import lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3w32_cstop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Open Scope nat_scope.
Theorem child_stop_three n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> chooseStop k q=CrossThree -> tailArith k q CrossThree ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q -> rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 childStopH n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q Ek K4 Stop Ar Lm Choice Gap. assert (K7:7<=k) by lia.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek (le_n _)) as U4.
 exact (lin3xs6_z_x04_stop.stop_of_exit n CrossThree (20+4*q) (3*PK k+8) K7 ltac:(fold k;lia) Lm Choice Gap (lin3xs6_z_w32_cthree.three_exit n K7 K4 Stop Ar U4) U4).
Qed.
