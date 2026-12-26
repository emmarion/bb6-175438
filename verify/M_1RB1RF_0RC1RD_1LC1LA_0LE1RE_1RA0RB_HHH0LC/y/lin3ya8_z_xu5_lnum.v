(* lin3ya8_z_xu5_lnum: lin3xu5_lnum over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e395_band lin3h92_meter lin3xs6_z_x07_site.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap lin3e20_zone lin3e41_tow lin3e331_unit.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e37_lean lin3e36_res lin3e36_resK lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
From L3 Require Import lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3y01g_cap.
From L3 Require lin3x07_short.
From L3 Require Import lin3e308_factor.
From L3 Require lin3ya8_z_xu5_line lin3x32_one lin3xs6_z_x32_one lin3x75_band lin3ya3_z_xs4_line lin3x32_band.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu5_lnum.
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
Theorem line_one_whole n : let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (level n mod 4=1)%nat -> (9<=k)%nat -> (first_dateO true k<=Q)%nat -> 0<y -> 2^pK k<=5*y ->
 exists fr,lin3xs6_z_x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) fr (lin3x07_short.qeShort n).
Proof.
 intros k Q y Irr K FD P Up. assert (K7:(7<=k)%nat) by (clear - K;lia).
 rewrite <-(lin3x32_one.size_one n K Irr).
 destruct (Z_lt_le_dec (15*y) (4*2^pK k)) as [Ed|Ed].
 - eexists. exact (lin3ya8_z_xu5_line.pass_one_lean n Irr K FD (lin3x75_band.line_one_refused n K7 FD Up) (lean_head_line n Irr K FD Up Ed)).
 - eexists. exact (lin3xs6_z_x32_one.pass_oneF n Irr K FD (lin3x32_band.line_one_band n K7 FD P Ed)).
Qed.
Definition oneAnyT (k:nat) (Q:Z) : bool := firstT k Q &&& overT k Q 5 1.
Theorem line_one_part n Q : (9<=level n)%nat -> (level n mod 4=1)%nat -> turnT (level n) Q=true -> oneAnyT (level n) Q=true -> lin3ya3_z_xs4_line.LinePass n.
Proof.
 intros K K41 T H. assert (K7:(7<=level n)%nat) by (clear - K;lia). unfold oneAnyT in H. rewrite lazy_and in H. destruct H as (F & A). destruct (band_base n Q T) as (E & Y & P).
 apply (over_ok _ _ Q E Y 5 1 ltac:(discriminate) ltac:(discriminate)) in A. rewrite Z.mul_1_l in A.
 destruct (line_one_whole n K41 K (first_ok n Q K7 T F) P A) as (fr & Pa).
 exists fr,(lin3x07_short.qeShort n). split;[exact Pa|]. split;[apply le_n|apply Nat.le_add_r].
Qed.
End WidthS.
