From L3 Require lin3e0_sim lin3e1b_sim9 lin3m3_ovf lin3s2_ax lin3s2_f1 lin3s2_frame lin3s2_level0 lin3s4_guard lin3s4_ret2 lin3s5_absorb lin3s5_child lin3s5_resume lin3s9_child.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s11_abs lin3s12_aend lin3s12_sweep lin3s13_vfresh lin3s13_sim.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition try_resume13 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if resumeGuard_v v then
    lin3s5_resume.seqM (move9_v v)
      (lin3s5_resume.orM lin3m3_ovf.try_bcovf (lin3s5_resume.orM lin3s9_child.try_child10 lin3s5_child.try_child2)) c
  else None.
Theorem try_resume13_sound v c c' k : mklmv c = Some v -> try_resume13 v c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  intros Hv. unfold try_resume13. destruct (resumeGuard_v v); [|discriminate].
  unfold lin3s5_resume.seqM. rewrite (move9_v_eq c v Hv).
  destruct (lin3e1b_sim9.move9 c) as [[c1 k1]|] eqn:E1; [|discriminate].
  destruct (lin3s5_resume.orM _ _ c1) as [[c2 k2]|] eqn:E2; [|discriminate].
  intro H. injection H as <- <-.
  apply (lin3e0_sim.LB_trans _ _ _ _ _ (lin3e1b_sim9.move9_sound _ _ _ E1)).
  revert E2. apply lin3s5_resume.orM_sound; [exact lin3m3_ovf.try_bcovf_sound|].
  apply lin3s5_resume.orM_sound; [exact lin3s9_child.try_child10_sound | exact lin3s5_child.try_child2_sound].
Qed.
Lemma try_resume13_none v c : try_resume13 v c = None -> try_resume1_v v c = None.
Proof.
  unfold try_resume13, try_resume1_v. destruct (resumeGuard_v v); [|reflexivity].
  unfold lin3s5_resume.seqM, lin3s5_resume.orM. intro H.
  destruct (move9_v v c) as [[c1 k1]|]; [|reflexivity].
  destruct (lin3m3_ovf.try_bcovf c1) as [[c2 k2]|]; [exact H|].
  destruct (lin3s9_child.try_child10 c1) as [[c2 k2]|]; [discriminate H|].
  exact H.
Qed.
Lemma firstM_split l1 f l2 i c :
  firstM (l1 ++ f :: l2) i c =
  match firstM l1 i c with
  | Some r => Some r
  | None => match f c with Some r => Some (i + length l1, r) | None => firstM l2 (S (i + length l1)) c end
  end.
Proof.
  revert i. induction l1 as [|g l1 IH]; intro i; cbn [app firstM length].
  - rewrite Nat.add_0_r. reflexivity.
  - destruct (g c) as [r|]; [reflexivity|]. rewrite IH. replace (S i + length l1) with (i + S (length l1)) by lia.
    reflexivity.
Qed.
Definition msPre (v : lmv) : list mac :=
  [ lin3s4_ret2.try_ret2; try_vdesc_v v; lin3s4_ret2.try_walkN2;
    try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v; try_bcovf_v v; try_reent_v v; try_beven_v v;
    try_chain9V_v v;
    try_death3_v v; try_aend4_vF v;
    lin3s2_level0.try_L0; lin3s2_ax.try_AX; lin3s2_frame.try_frame lin3s2_f1.tbl1; try_train_v v; try_traing_v v;
    try_fdesc13_v v; try_contact_v v; try_contact0_v v; try_iterV_v v; lin3s4_guard.try_identG;
    try_sweep3F; try_absorb8F_w lin3s5_absorb.fuA lin3s5_absorb.fuL v ].
Definition msPost (v : lmv) : list mac := [ try_vdesc2_v13 v; try_ddj_v v; try_junc_v v; try_win_v v; try_loc_v v ].
Lemma ms43_split v : ms43 v = msPre v ++ try_resume1_v v :: msPost v.
Proof. reflexivity. Qed.
Definition ms44 (v : lmv) : list mac := msPre v ++ try_resume13 v :: msPost v.
