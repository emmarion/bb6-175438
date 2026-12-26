(* lin3ya0_z_xe3_line: lin3xe3_line, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3r_rules.
From L3 Require lin3b2_rle lin3e221_loop lin3e671_law lin3e223_place lin3f10_guard lin3xs6_z_f10_guard lin3xe4_kid lin3ya0_z_xe4_kid lin3xe4_miss lin3ya0_z_xe4_miss lin3xe4_head lin3xs6_z_xe4_head lin3xe4_child lin3xs6_z_xe4_child lin3xe4_site lin3x32_frame lin3xs6_z_x32_frame lin3i22_rear lin3v05_end lin3xe3_root lin3xe3_bottom lin3xs6_z_xe3_bottom.
From L3 Require Import lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xe3_line.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e223_place.upperP lin3x05_guard.contact lin3xe3_root.lean2Bottom.
Theorem bottom_law k : 7<=k -> lin3e671_law.rootDate k mod 4=3 -> lin3xe4_miss.missBand k ->
 lin3xs6_z_xe4_head.bottomLaw (lin3xe3_root.lean2Bottom k) k (6*lin3e223_place.upperP k+18).
Proof.
 intros K M B U y e Y Lim F.
 exact (lin3xs6_z_xe3_bottom.bottom_lean2 k U 19 y e K M B ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim F).
Qed.
Theorem lean2_line (n0 z:nat) (r:RegLevel) (src:Q*tape) :
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> lin3ya0_z_xe4_kid.kidM n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H.
 exact (lin3ya0_z_xe4_kid.m_line n0 z r _ _ src (root_law (S n0)) (bottom_law _) (le_n _) Start Nx H).
Qed.
End WidthS.
