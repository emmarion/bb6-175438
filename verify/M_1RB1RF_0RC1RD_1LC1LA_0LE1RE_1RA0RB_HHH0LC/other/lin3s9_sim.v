From L3 Require lin3m3_beven lin3m3_ovf lin3m3_reent lin3r3_macro lin3r4_loc lin3r4_win lin3s4_aend lin3s4_contact0 lin3s4_guard lin3s4_ident lin3s4_ret2 lin3s4_sweep3 lin3s4_traing lin3s5_resume lin3s5_vdesc lin3s6_dd lin3s6_guard lin3s6_kd lin3s8_absorb lin3s9_chain lin3s9_child lin3s9_flev.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3s2_train lin3s2_level0 lin3s2_ax lin3s2_frame lin3s2_f1 lin3s3_vdesc lin3s3_contact lin3s4_sim.
From Coq Require Import List Arith Lia NArith PArith.
Import ListNotations.
Definition ms39 : list mac :=
  [ lin3s4_ret2.try_ret2; try_vdesc; lin3s4_ret2.try_walkN2;
    lin3s9_child.try_child10; lin3m3_ovf.try_bcovf; lin3m3_reent.try_reent; lin3m3_beven.try_beven;
    lin3s9_chain.try_chain9V;
    lin3s6_kd.try_death3; lin3s4_aend.try_aend4;
    try_L0; try_AX; try_frame tbl1; try_train; lin3s4_traing.try_traing;
    lin3s9_flev.try_fdesc13; try_contact; lin3s4_contact0.try_contact0; lin3s6_guard.try_iterV; lin3s4_guard.try_identG; lin3s4_sweep3.try_sweep3; lin3s8_absorb.try_absorb8; lin3s5_resume.try_resume1; lin3s5_vdesc.try_vdesc2; lin3s6_dd.try_ddj; lin3r3_macro.try_junc; lin3r4_win.try_win; lin3r4_loc.try_loc ].
Lemma ms39_sound : Forall MSound ms39.
Proof.
  unfold ms39, MSound.
  repeat constructor.
  - exact lin3s4_ret2.try_ret2_sound.
  - exact try_vdesc_sound.
  - exact lin3s4_ret2.try_walkN2_sound.
  - exact lin3s9_child.try_child10_sound.
  - exact lin3m3_ovf.try_bcovf_sound.
  - exact lin3m3_reent.try_reent_sound.
  - exact lin3m3_beven.try_beven_sound.
  - exact lin3s9_chain.try_chain9V_sound.
  - exact lin3s6_kd.try_death3_sound.
  - exact lin3s4_aend.try_aend4_sound.
  - exact try_L0_sound.
  - exact try_AX_sound.
  - intros c c' k. exact (try_frame_sound tbl1 c c' k tbl1_ok).
  - exact try_train_sound.
  - exact lin3s4_traing.try_traing_sound.
  - exact lin3s9_flev.try_fdesc13_sound.
  - exact try_contact_sound.
  - exact lin3s4_contact0.try_contact0_sound.
  - exact lin3s6_guard.try_iterV_sound.
  - exact (lin3s4_guard.guarded_sound _ lin3s4_ident.try_ident_sound).
  - exact lin3s4_sweep3.try_sweep3_sound.
  - exact lin3s8_absorb.try_absorb8_sound.
  - exact lin3s5_resume.try_resume1_sound.
  - exact lin3s5_vdesc.try_vdesc2_sound.
  - exact lin3s6_dd.try_ddj_sound.
  - exact lin3r3_macro.try_junc_sound.
  - exact lin3r4_win.try_win_sound.
  - exact lin3r4_loc.try_loc_sound.
Qed.
Definition move39 (c : rcfg) := moveL ms39 c.
