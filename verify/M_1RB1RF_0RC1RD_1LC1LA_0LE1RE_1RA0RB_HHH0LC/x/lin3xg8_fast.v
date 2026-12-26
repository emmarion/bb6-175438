(* lin3xg8_fast: names for level files, regular and child routes: Cq is the fast form of the checker C, C_eq : Cq = C, C_by : Cq = true -> C = true *)
From L3 Require lin3ex4_wide lin3xd7_reg lin3xd8_reg lin3xe2_reg lin3xe6_reg lin3xe9_reg lin3xf1_reg lin3xf5_kid lin3xg8_high lin3xg8_reg lin3y03_level.
Definition allRq := lin3xg8_reg.q_xd8_reg_allR.
Theorem allR_eq n0 z r : allRq n0 z r=lin3xd8_reg.allR n0 z r. Proof. exact (lin3xg8_reg.q_xd8_reg_allR_ok n0 z r). Qed.
Theorem allR_by n0 z r : allRq n0 z r=true -> lin3xd8_reg.allR n0 z r=true. Proof. rewrite allR_eq. exact (fun H=>H). Qed.
Definition allWq := lin3xg8_reg.q_ex4_wide_allW.
Theorem allW_eq n0 z r : allWq n0 z r=lin3ex4_wide.allW n0 z r. Proof. exact (lin3xg8_reg.q_ex4_wide_allW_ok n0 z r). Qed.
Theorem allW_by n0 z r : allWq n0 z r=true -> lin3ex4_wide.allW n0 z r=true. Proof. rewrite allW_eq. exact (fun H=>H). Qed.
Definition regTq := lin3xg8_reg.q_y03_level_regT.
Theorem regT_eq n0 z r : regTq n0 z r=lin3y03_level.regT n0 z r. Proof. exact (lin3xg8_reg.q_y03_level_regT_ok n0 z r). Qed.
Theorem regT_by n0 z r : regTq n0 z r=true -> lin3y03_level.regT n0 z r=true. Proof. rewrite regT_eq. exact (fun H=>H). Qed.
Definition lowLevelTq := lin3xg8_reg.q_xd7_reg_lowLevelT.
Theorem lowLevelT_eq n0 z r : lowLevelTq n0 z r=lin3xd7_reg.lowLevelT n0 z r. Proof. exact (lin3xg8_reg.q_xd7_reg_lowLevelT_ok n0 z r). Qed.
Theorem lowLevelT_by n0 z r : lowLevelTq n0 z r=true -> lin3xd7_reg.lowLevelT n0 z r=true. Proof. rewrite lowLevelT_eq. exact (fun H=>H). Qed.
Definition pass2Tq := lin3xg8_high.q_xf1_reg_pass2T.
Theorem pass2T_eq n0 z r : pass2Tq n0 z r=lin3xf1_reg.pass2T n0 z r. Proof. exact (lin3xg8_high.q_xf1_reg_pass2T_ok n0 z r). Qed.
Theorem pass2T_by n0 z r : pass2Tq n0 z r=true -> lin3xf1_reg.pass2T n0 z r=true. Proof. rewrite pass2T_eq. exact (fun H=>H). Qed.
Definition uniLevelTq := lin3xg8_high.q_xe2_reg_uniLevelT.
Theorem uniLevelT_eq n0 z r : uniLevelTq n0 z r=lin3xe2_reg.uniLevelT n0 z r. Proof. exact (lin3xg8_high.q_xe2_reg_uniLevelT_ok n0 z r). Qed.
Theorem uniLevelT_by n0 z r : uniLevelTq n0 z r=true -> lin3xe2_reg.uniLevelT n0 z r=true. Proof. rewrite uniLevelT_eq. exact (fun H=>H). Qed.
Definition goneAllq := lin3xg8_high.q_xf5_kid_goneAll.
Theorem goneAll_eq n0 z r : goneAllq n0 z r=lin3xf5_kid.goneAll n0 z r. Proof. exact (lin3xg8_high.q_xf5_kid_goneAll_ok n0 z r). Qed.
Theorem goneAll_by n0 z r : goneAllq n0 z r=true -> lin3xf5_kid.goneAll n0 z r=true. Proof. rewrite goneAll_eq. exact (fun H=>H). Qed.
Definition zeroRq := lin3xg8_high.q_xe9_reg_zeroR.
Theorem zeroR_eq n0 z r : zeroRq n0 z r=lin3xe9_reg.zeroR n0 z r. Proof. exact (lin3xg8_high.q_xe9_reg_zeroR_ok n0 z r). Qed.
Theorem zeroR_by n0 z r : zeroRq n0 z r=true -> lin3xe9_reg.zeroR n0 z r=true. Proof. rewrite zeroR_eq. exact (fun H=>H). Qed.
Definition wideLowTq := lin3xg8_high.q_xe6_reg_wideLowT.
Theorem wideLowT_eq n0 z r : wideLowTq n0 z r=lin3xe6_reg.wideLowT n0 z r. Proof. exact (lin3xg8_high.q_xe6_reg_wideLowT_ok n0 z r). Qed.
Theorem wideLowT_by n0 z r : wideLowTq n0 z r=true -> lin3xe6_reg.wideLowT n0 z r=true. Proof. rewrite wideLowT_eq. exact (fun H=>H). Qed.
