(* lin3ya3_z_xu1_pass: lin3xu1_pass over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3ya0_z_w48_c_y01g_num lin3ya0_z_xk4_wide.
From L3 Require lin3ya3_z_xs4_line lin3ya3_z_xt6_lnum lin3ya0_z_ex6u_fast lin3ya0_z_xg2_level lin3ya0_z_xf3_level lin3ya0_z_xf3_olevel lin3ya0_z_xf3_qlevel.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu1_pass.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition passM (k:nat) (Q:Z) : bool := if lin3ya3_z_xs4_line.passAny k Q then true else lin3ya3_z_xt6_lnum.threeAnyT k Q.
Theorem pass_M N Q : 9<=level N -> level N mod 4=1 -> lin3ya0_z_w48_c_y01g_num.turnT (level N) Q=true -> passM (level N) Q=true -> lin3ya3_z_xs4_line.LinePass N.
Proof. intros K9 K41 T H. unfold passM in H. destruct (lin3ya3_z_xs4_line.passAny (level N) Q) eqn:E;[exact (lin3ya3_z_xs4_line.pass_any N Q K9 K41 T E)|exact (lin3ya3_z_xt6_lnum.line_three_any N Q K9 K41 T H)]. Qed.
Definition lineProdM (N:nat) (r:LineLevel) : bool := passM (level N) (lQ r) &&& lin3ya3_z_xs4_line.restT N r.
Definition lineProdMF (N:nat) (r:LineLevel) : bool := passM (level N) (lQ r) &&& lin3ya3_z_xs4_line.restF N r.
Theorem line_prodM_eq N r : lineProdMF N r=lineProdM N r.
Proof.
 unfold lineProdMF,lineProdM,lin3ya3_z_xs4_line.restF,lin3ya3_z_xs4_line.restT,lin3ya0_z_xf3_olevel.baseO,lin3ya0_z_xf3_qlevel.baseO,lin3ya0_z_xf3_level.baseX,lin3ya0_z_xg2_level.baseG.
 rewrite lin3ya0_z_xk4_wide.onRow_K. unfold lin3ya0_z_xf3_olevel.tableOF,lin3ya0_z_xf3_olevel.tableO,lin3ya0_z_xf3_qlevel.tableOF,lin3ya0_z_xf3_qlevel.tableO,lin3ya0_z_xf3_level.tableXF,lin3ya0_z_xf3_level.tableX.
 rewrite !lin3ya0_z_ex6u_fast.rows_l,lin3ya0_z_xf3_level.rows_x. reflexivity.
Qed.
End WidthS.
