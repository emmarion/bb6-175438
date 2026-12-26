(* lin3ya0_z_xg8_fast: lin3xg8_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3ex4_wide lin3ya0_z_ex4_wide lin3xd7_reg lin3ya0_z_xd7_reg lin3xd8_reg lin3ya0_z_xd8_reg lin3xe2_reg lin3ya0_z_xe2_reg lin3xe6_reg lin3ya0_z_xe6_reg lin3xe9_reg lin3ya0_z_xe9_reg lin3xf1_reg lin3ya0_z_xf1_reg lin3xf5_kid lin3ya0_z_xf5_kid lin3xg8_high lin3ya0_z_xg8_high lin3xg8_reg lin3ya0_z_xg8_reg lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xg8_fast.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition allRq := lin3ya0_z_xg8_reg.q_xd8_reg_allR.
Theorem allR_eq n0 z r : allRq n0 z r=lin3ya0_z_xd8_reg.allR n0 z r. Proof. exact (lin3ya0_z_xg8_reg.q_xd8_reg_allR_ok n0 z r). Qed.
Definition uniLevelTq := lin3ya0_z_xg8_high.q_xe2_reg_uniLevelT.
Theorem uniLevelT_eq n0 z r : uniLevelTq n0 z r=lin3ya0_z_xe2_reg.uniLevelT n0 z r. Proof. exact (lin3ya0_z_xg8_high.q_xe2_reg_uniLevelT_ok n0 z r). Qed.
End WidthS.
