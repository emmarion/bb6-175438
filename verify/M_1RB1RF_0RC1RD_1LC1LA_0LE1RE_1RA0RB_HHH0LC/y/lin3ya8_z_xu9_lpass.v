(* lin3ya8_z_xu9_lpass: lin3xu9_lpass over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3xs4_line lin3ya3_z_xs4_line.
From L3 Require Import lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3ya8_z_xu9_line lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu9_lpass.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Theorem line_drop_pass N Q : 9<=level N -> level N mod 4=1 -> lin3ya0_z_w48_c_y01g_num.turnT (level N) Q=true -> lin3ya8_z_xu9_line.dropT (level N) Q=true -> LinePass N.
Proof. intros K9 K41 Tu H. unfold LinePass. do 2 eexists. exact (lin3ya8_z_xu9_line.pass_drop N Q K9 Tu K41 H). Qed.
End WidthS.
