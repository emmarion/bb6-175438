(* lin3ya3_z_xs8_lband: lin3xs8_lband over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e395_band lin3f27_fold lin3h92_meter.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e227_relay lin3h05_origin lin3e137_cnt lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
From L3 Require Import lin3y01h_cap.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xs8_lband.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition fullLineT (k:nat) (Q:Z) : bool := lin3w48_c_y01g_num.firstT k Q &&& lin3ya0_z_w48_c_y01g_num.underT k Q (75*266864896+1) 11 &&& lin3ya0_z_w48_c_y01g_num.overT k Q (160*266864896) 1.
Theorem full_line_ok N Q : 9<=level N -> lin3ya0_z_w48_c_y01g_num.turnT (level N) Q=true -> fullLineT (level N) Q=true -> fullLine N.
Proof.
 intros K T H. assert (K7:7<=level N) by (clear - K;lia).
 unfold fullLineT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (lin3ya0_z_w48_c_y01g_num.band_base N Q T) as (E & Y & P).
 apply (lin3ya0_z_w48_c_y01g_num.under_ok _ _ Q E Y (75*266864896+1) 11 ltac:(discriminate) ltac:(discriminate)) in A.
 apply (lin3ya0_z_w48_c_y01g_num.over_ok _ _ Q E Y (160*266864896) 1 ltac:(discriminate) ltac:(discriminate)) in B.
 apply (full_of_price N K7 (lin3ya0_z_w48_c_y01g_num.first_ok N Q K7 T F)).
 apply (line_full_price N K7 (lin3ya0_z_w48_c_y01g_num.first_ok N Q K7 T F) P);revert A B P;generalize (lin3h92_meter.measuredL (level N) (lastTurnL (level N))) (2^lin3e83_law.pK (level N))%Z;clear;intros;lia.
Qed.
End WidthS.
