(* lin3ya0_z_xr3_reg: lin3xr3_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xs6_z_x32_frame lin3xm2_reg lin3ya0_z_xm2_reg lin3xm8_reg lin3ya0_z_xm8_reg lin3xn0_reg lin3ya0_z_xn0_reg lin3xo1_reg lin3ya0_z_xo1_reg lin3xp0_reg lin3ya0_z_xp0_reg lin3xp1_reg lin3ya0_z_xp1_reg lin3xp7_reg lin3ya0_z_xp7_reg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_level lin3ya0_z_y03_level lin3xh0_reg lin3ya0_z_xh0_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xr3_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition allR7 : nat->nat->anyLevel->bool := lin3ya0_z_xp7_reg.goneOver (lin3ya0_z_xp1_reg.oneAnyOver (lin3ya0_z_xp0_reg.threeOver lin3ya0_z_xo1_reg.allR5)).
Theorem all_levelR7 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR7 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. exact (lin3ya0_z_xp7_reg.gone_over_level _ (lin3ya0_z_xp1_reg.one_over_level _ (lin3ya0_z_xp0_reg.three_over_level _ lin3ya0_z_xo1_reg.all_levelR5)) n0 z t src). Qed.
Theorem all_lineR7 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR7 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry (S n0) z dst.
Proof. exact (lin3ya0_z_xp7_reg.gone_over_line _ (lin3ya0_z_xp1_reg.one_over_line _ (lin3ya0_z_xp0_reg.three_over_line _ lin3ya0_z_xo1_reg.all_lineR5)) n0 z t src). Qed.
End WidthS.
