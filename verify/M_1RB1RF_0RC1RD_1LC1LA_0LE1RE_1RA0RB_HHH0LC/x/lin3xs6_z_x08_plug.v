(* lin3xs6_z_x08_plug: lin3x08_plug WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x08_plug. *)
From BusyCoq Require Individual62.
From L3 Require lin3e221_loop lin3e257_measured lin3e259_index lin3e395_band lin3e664_solid lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h90_root lin3h92_meter lin3v20_lfour lin3w09_root lin3x03_mid lin3x03_root lin3x07_cross lin3xs6_z_x07_cross lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site lin3x08_ready lin3xs6_z_x08_ready lin3x08_root lin3x08_tick.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h05_origin lin3h15_e504_hist.
Import ListNotations.
From L3 Require Import lin3h17_e546_gate.
From L3 Require Import lin3x08_plug.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation rootReady := lin3x08_ready.rootReady.
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Theorem stop_fourR n CR v : level n mod 4=1 -> 9<=level n -> rootReady n CR -> lin3v20_lfour.fourBand n ->
 lin3xs6_z_x07_site.lineStopV n CR v (wid n) (S (lin3h92_meter.lastTurnL (level n))) lin3f27_link.F1 (lin3v20_lfour.qeFour n).
Proof.
 intros Irr K RR B. assert (K7:7<=level n) by (clear - K;lia).
 exact (lin3xs6_z_x08_ready.stop_passR n CR v _ lin3f27_link.F1 _ K7 RR (lin3xs6_z_x07_cross.pass_fourF n Irr K (lin3x08_ready.ready_gate n CR RR) B)).
Qed.
