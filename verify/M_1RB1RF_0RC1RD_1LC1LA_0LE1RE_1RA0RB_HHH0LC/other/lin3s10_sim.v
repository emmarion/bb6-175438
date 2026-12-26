From L3 Require lin3s4_guard lin3s4_ret2 lin3s4_sweep3 lin3s5_absorb lin3s5_child lin3s9_sim.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s4_sim lin3s2_level0 lin3s2_ax lin3s2_frame lin3s2_f1 lin3s10_lm.
From Coq Require Import List Arith NArith PArith.
Import ListNotations.
Definition ms40 (v : lmv) : list mac :=
  [ lin3s4_ret2.try_ret2; try_vdesc_v v; lin3s4_ret2.try_walkN2;
    try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v; try_bcovf_v v; try_reent_v v; try_beven_v v;
    try_chain9V_v v;
    try_death3_v v; try_aend4_v v;
    try_L0; try_AX; try_frame tbl1; try_train_v v; try_traing_v v;
    try_fdesc13_v v; try_contact_v v; try_contact0_v v; try_iterV_v v; lin3s4_guard.try_identG;
    lin3s4_sweep3.try_sweep3; try_absorb8F_v lin3s5_absorb.fuA lin3s5_absorb.fuL v; try_resume1_v v; try_vdesc2_v v;
    try_ddj_v v; try_junc_v v; try_win_v v; try_loc_v v ].
Definition move40 (c : rcfg) : option (nat * (rcfg * N)) :=
  match mklmv c with
  | Some v =>
    match firstM (ms40 v) 0 c with
    | Some r => Some r
    | None => match move9_v v c with Some r => Some (99, r) | None => None end
    end
  | None => moveL lin3s9_sim.ms39 c
  end.
Lemma firstM_ext c : forall l1 l2 i, Forall2 (fun f g : mac => f c = g c) l1 l2 -> firstM l1 i c = firstM l2 i c.
Proof.
  intros l1 l2 i H. revert i. induction H as [|f g l1 l2 Hfg _ IH]; intro i; [reflexivity|].
  cbn [firstM]. rewrite Hfg. destruct (g c); [reflexivity|]. apply IH.
Qed.
Lemma ms40_ext c v : mklmv c = Some v -> Forall2 (fun f g : mac => f c = g c) (ms40 v) lin3s9_sim.ms39.
Proof.
  intro H. unfold ms40, lin3s9_sim.ms39.
  repeat constructor.
  - exact (try_vdesc_v_eq c v H).
  - exact (try_child10F_v_eq _ _ _ c v H).
  - exact (try_bcovf_v_eq c v H).
  - exact (try_reent_v_eq c v H).
  - exact (try_beven_v_eq c v H).
  - exact (try_chain9V_v_eq c v H).
  - exact (try_death3_v_eq c v H).
  - exact (try_aend4_v_eq c v H).
  - exact (try_train_v_eq c v H).
  - exact (try_traing_v_eq c v H).
  - exact (try_fdesc13_v_eq c v H).
  - exact (try_contact_v_eq c v H).
  - exact (try_contact0_v_eq c v H).
  - exact (try_iterV_v_eq c v H).
  - exact (try_absorb8F_v_eq _ _ c v H).
  - exact (try_resume1_v_eq c v H).
  - exact (try_vdesc2_v_eq c v H).
  - exact (try_ddj_v_eq c v H).
  - exact (try_junc_v_eq c v H).
  - exact (try_win_v_eq c v H).
  - exact (try_loc_v_eq c v H).
Qed.
Theorem move40_eq c : move40 c = lin3s9_sim.move39 c.
Proof.
  unfold move40, lin3s9_sim.move39, moveL. destruct (mklmv c) as [v|] eqn:H; [|reflexivity].
  rewrite (firstM_ext c _ _ 0 (ms40_ext c v H)), (move9_v_eq c v H). reflexivity.
Qed.
Theorem move40_sound c j c' k : move40 c = Some (j, (c', k)) -> LB (denote c) (denote c') k.
Proof. rewrite move40_eq. exact (moveL_sound _ lin3s9_sim.ms39_sound c j c' k). Qed.
