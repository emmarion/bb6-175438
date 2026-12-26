(* lin3ya0_z_xh0_short: lin3xh0_short, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require Import lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xg2_level lin3ya0_z_xg2_level lin3xg2_dates lin3ya0_z_xg2_dates lin3xe5_level lin3ya0_z_xe5_level lin3xh4_pass lin3ya0_z_xh4_pass lin3xh4_wide lin3ya0_z_xh4_wide lin3xg8_line lin3ya0_z_xg8_line.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xh0_short.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition shortLineq (N:nat) (r:LineLevel) : bool := match lS r with
 | MergeShort | MergeFull => if lin3ya0_z_xh4_pass.shortT2 (lin3e221_loop.level N) (lQ r)
   then lin3ya0_z_xg8_line.q_xg2_level_baseG (lin3xg2_dates.onRow lin3ya0_z_xg8_line.q_xg2_dates_rowsDF) lin3ya0_z_xg8_line.q_xe5_level_rootT32 N r else false
 | _ => false end.
Theorem shortLineq_ok N r : shortLineq N r=lin3ya0_z_xh4_wide.shortLineF N r.
Proof.
 unfold shortLineq,lin3ya0_z_xh4_wide.shortLineF,lin3ya0_z_xh4_wide.shortG.
 rewrite (lin3ya0_z_xg8_line.q_xg2_level_baseG_ok _ (lin3xg2_dates.onRow lin3ya0_z_xg2_dates.rowsDF) _ lin3ya0_z_xe5_level.rootT32
   (lin3xg8_line.onRow_ext _ _ lin3ya0_z_xg8_line.q_xg2_dates_rowsDF_ok) lin3ya0_z_xg8_line.q_xe5_level_rootT32_ok). reflexivity.
Qed.
End WidthS.
