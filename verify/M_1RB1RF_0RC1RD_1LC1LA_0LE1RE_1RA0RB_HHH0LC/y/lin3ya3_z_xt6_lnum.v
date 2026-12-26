(* lin3ya3_z_xt6_lnum: lin3xt6_lnum over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e395_band lin3h92_meter lin3x03_tape lin3xs6_z_x07_site.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap lin3e20_zone lin3e41_tow lin3e331_unit.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e37_lean lin3e36_res lin3e36_resK lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
From L3 Require Import lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3y01g_cap.
From L3 Require lin3ya3_z_xt6_line lin3x31_line lin3x28_full lin3x07_short lin3x03_tape.
From L3 Require Import lin3e308_factor.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xt6_lnum.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq Z.pow lin3h92_meter.lastTurnL.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Definition threeAnyT (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q (160*1021+1) 1 &&& overT k Q (1280*1021) 1.
Theorem line_three_any n Q : (9<=level n)%nat -> (level n mod 4=1)%nat -> turnT (level n) Q=true -> threeAnyT (level n) Q=true ->
 exists fr qe,lin3xs6_z_x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) fr qe /\ (lin3x07_short.qeShort n<=qe<=lin3x07_short.qeShort n+8)%nat.
Proof.
 intros K K41 T H. assert (K7:(7<=level n)%nat) by (clear - K;lia). unfold threeAnyT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (band_base n Q T) as (E & Y & P).
 apply (under_ok _ _ Q E Y (160*1021+1) 1 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (1280*1021) 1 ltac:(discriminate) ltac:(discriminate)) in B.
 pose proof (first_ok n Q K7 T F) as Fd.
 assert (A':160*1021*measuredL (level n) (lastTurnL (level n))<2^pK (level n)) by (revert A P;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia).
 assert (B':2^pK (level n)<=5*256*1021*measuredL (level n) (lastTurnL (level n))) by (revert B;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia).
 pose proof (lin3x31_line.qe_near n) as Nr.
 destruct (lin3ya3_z_xt6_line.pass_three_any n K41 K Fd (line_three_spec n K7 Fd P A' B')) as [Pa|Pa];do 2 eexists;(split;[exact Pa|]);[|exact Nr].
 revert Nr. unfold lin3x28_full.qeFull,lin3x28_full.frontFull,lin3x07_short.qeShort. destruct (Nat.even _);cbn [lin3x03_tape.slack];clear;lia.
Qed.
End WidthS.
