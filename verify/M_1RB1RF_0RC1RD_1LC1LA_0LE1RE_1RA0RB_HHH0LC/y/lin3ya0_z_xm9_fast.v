(* lin3ya0_z_xm9_fast: lin3xm9_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3e221_loop lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3xe5_level lin3ya0_z_xe5_level lin3xg2_dates lin3ya0_z_xg2_dates lin3xg2_level lin3ya0_z_xg2_level lin3xh0_line lin3ya0_z_xh0_line lin3xk4_wide lin3ya0_z_xk4_wide lin3xk4_fast lin3ya0_z_xk4_fast lin3xm2_line lin3ya0_z_xm2_line lin3xm2_fast lin3ya0_z_xm2_fast lin3xm9_pass lin3ya0_z_xm9_pass lin3xm9_wide lin3ya0_z_xm9_wide.
From L3 Require Import lin3xg8_line lin3ya0_z_xg8_line lin3xg8_pow lin3ya0_z_xg8_pow lin3xg8_tac.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xm9_fast.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope Z_scope.
Definition twoTestQ := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xm9_pass.twoLeanT] in lin3ya0_z_xm9_pass.twoLeanT in let b:=eval pattern lin3ya0_z_w48_c_y01g_num.underT,lin3ya0_z_w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma twoTestQ_ok k Q : twoTestQ k Q=lin3ya0_z_xm9_pass.twoLeanT k Q.
Proof. unfold twoTestQ,lin3ya0_z_xm9_pass.twoLeanT. rewrite q_w48_c_y01g_num_underT_ok,q_w48_c_y01g_num_overT_ok. reflexivity. Qed.
Definition twoLineQ (N:nat) (r:lin3ex6u_base.LineLevel) : bool := match lin3ex6u_base.lS r with
 | lin3ex6u_base.CrossTwo => if twoTestQ (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then q_xg2_level_baseG (lin3xg2_dates.onRow lin3ya0_z_xk4_fast.rowsKQ) q_xe5_level_rootT32 N r else false
 | _ => false end.
Theorem twoLineQ_eq N r : twoLineQ N r=lin3ya0_z_xm9_wide.twoLine N r.
Proof.
 rewrite <-lin3ya0_z_xm9_wide.twoLine_eq. unfold twoLineQ,lin3ya0_z_xm9_wide.twoLineF,lin3ya0_z_xm9_wide.twoLeanG.
 rewrite twoTestQ_ok,(q_xg2_level_baseG_ok _ (lin3xg2_dates.onRow lin3ya0_z_xk4_wide.rowsKF) _ lin3ya0_z_xe5_level.rootT32 lin3ya0_z_xk4_fast.tabQ_ok q_xe5_level_rootT32_ok). reflexivity.
Qed.
Definition allL4q (N:nat) (t:lin3xh0_line.anyLine) : bool := match t with
 | lin3xh0_line.Line r => if twoLineQ N r then true else lin3ya0_z_xm2_fast.lineAllq N r | lin3xh0_line.Occ _ => lin3ya0_z_xm2_fast.allL3q N t end.
Theorem allL4_eq N t : allL4q N t=lin3ya0_z_xm9_wide.allL4 N t.
Proof.
 destruct t as [r|r];cbn [allL4q lin3ya0_z_xm9_wide.allL4];[|exact (lin3ya0_z_xm2_fast.allL3_eq N (lin3xh0_line.Occ r))].
 unfold lin3ya0_z_xm9_wide.twoOver. rewrite twoLineQ_eq,lin3ya0_z_xm2_fast.lineAll_eq. reflexivity.
Qed.
Theorem allL4_by N t : allL4q N t=true -> lin3ya0_z_xm9_wide.allL4 N t=true. Proof. rewrite allL4_eq. exact (fun H=>H). Qed.
End WidthS.
