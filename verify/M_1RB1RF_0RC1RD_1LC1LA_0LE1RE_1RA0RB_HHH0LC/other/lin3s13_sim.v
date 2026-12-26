From L3 Require lin3s2_ax lin3s2_f1 lin3s2_frame lin3s2_level0 lin3s4_guard lin3s4_ret2 lin3s5_absorb lin3s5_child.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s10_sim lin3s11_abs lin3s11_sim lin3s12_aend lin3s12_sweep lin3s12_sim lin3s13_vfresh.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition ms43 (v : lmv) : list mac :=
  [ lin3s4_ret2.try_ret2; try_vdesc_v v; lin3s4_ret2.try_walkN2;
    try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v; try_bcovf_v v; try_reent_v v; try_beven_v v;
    try_chain9V_v v;
    try_death3_v v; try_aend4_vF v;
    lin3s2_level0.try_L0; lin3s2_ax.try_AX; lin3s2_frame.try_frame lin3s2_f1.tbl1; try_train_v v; try_traing_v v;
    try_fdesc13_v v; try_contact_v v; try_contact0_v v; try_iterV_v v; lin3s4_guard.try_identG;
    try_sweep3F; try_absorb8F_w lin3s5_absorb.fuA lin3s5_absorb.fuL v; try_resume1_v v; try_vdesc2_v13 v;
    try_ddj_v v; try_junc_v v; try_win_v v; try_loc_v v ].
Theorem ms43_first v c i : firstM (ms43 v) i c = firstM (ms42 v) i c.
Proof.
  apply firstM_ext. unfold ms43, ms42.
  repeat (apply Forall2_cons; [match goal with
                               | |- try_vdesc2_v13 _ _ = _ => apply try_vdesc2_v13_eq
                               | |- _ => reflexivity
                               end|]).
  apply Forall2_nil.
Qed.
Definition move43 (c : rcfg) : option (nat * (rcfg * N)) :=
  match mklmv c with
  | Some v =>
    if (bigFD v || bigCH v || bigFF v)%bool then None else
    match firstM (ms43 v) 0 c with
    | Some r => Some r
    | None => match move9_v v c with Some r => Some (99, r) | None => None end
    end
  | None => moveL ms39F c
  end.
Theorem move43_eq c : move43 c = move42 c.
Proof. unfold move43, move42. destruct (mklmv c) as [v|]; [|reflexivity]. rewrite ms43_first. reflexivity. Qed.
Theorem move43_sound c j c' k : move43 c = Some (j, (c', k)) -> LB (denote c) (denote c') k.
Proof. rewrite move43_eq. apply move42_sound. Qed.
