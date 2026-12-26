From L3 Require lin3s2_ax lin3s2_f1 lin3s2_frame lin3s2_level0 lin3s4_guard lin3s4_ret2 lin3s5_absorb lin3s5_child.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3s4_sim lin3s10_lm lin3s10_sim lin3s11_abs lin3s12_aend lin3s12_sweep lin3s13_resume lin3s13_guard lin3s13_konst.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition msPre46 (v : lmv) : list mac :=
  [ lin3s4_ret2.try_ret2; try_vdesc_v v; lin3s4_ret2.try_walkN2;
    try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v; try_bcovf_v v; try_reent_v v; try_beven_v13 v;
    try_chain9V_v v;
    try_death3_v v; try_aend4_vF v;
    lin3s2_level0.try_L0; lin3s2_ax.try_AX; lin3s2_frame.try_frame lin3s2_f1.tbl1; try_train_v13 v; try_traing_v13 v;
    try_fdesc13_v v; try_contact_v v; try_contact0_v v; try_iterV_v v; lin3s4_guard.try_identG;
    try_sweep3F; try_absorb8F_w lin3s5_absorb.fuA lin3s5_absorb.fuL v ].
Definition ms46 (v : lmv) : list mac := msPre46 v ++ try_resume13 v :: msPost v.
Theorem ms46_first v c i : firstM (ms46 v) i c = firstM (ms44 v) i c.
Proof.
  apply firstM_ext. unfold ms46, ms44, msPre46, msPre, msPost. cbn [app].
  repeat (apply Forall2_cons; [match goal with
                               | |- try_beven_v13 _ _ = _ => apply try_beven_v13_eq
                               | |- try_train_v13 _ _ = _ => apply try_train_v13_eq
                               | |- try_traing_v13 _ _ = _ => apply try_traing_v13_eq
                               | |- _ => reflexivity
                               end|]).
  apply Forall2_nil.
Qed.
Definition moveG2 (g : lmv -> bool) (c : rcfg) : option (nat * (rcfg * N)) :=
  match mklmv c with
  | Some v =>
    if g v then None else
    match firstM (ms46 v) 0 c with
    | Some r => Some r
    | None => match move9_v v c with Some r => Some (99, r) | None => None end
    end
  | None => moveL ms39F c
  end.
Theorem moveG2_eq g c : moveG2 g c = moveG g c.
Proof. unfold moveG2, moveG. destruct (mklmv c) as [v|]; [|reflexivity]. rewrite ms46_first. reflexivity. Qed.
