From L3 Require lin3s2_ax lin3s2_f1 lin3s2_frame lin3s2_level0 lin3s4_guard lin3s4_ret2 lin3s5_absorb lin3s5_child.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s10_sim lin3s11_abs lin3s11_tape lin3s11_sim lin3s12_sweep lin3s12_sim lin3s13_resume lin3s13_konst lin3s13_reent lin3s13_ms47 lin3s13_fdacc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition msPre48 (v : lmv) : list mac :=
  [ lin3s4_ret2.try_ret2; try_vdesc_v v; lin3s4_ret2.try_walkN2;
    try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v; try_bcovf_v v; try_reent_v13 v; try_beven_v13 v;
    try_chain9V_v v;
    try_death3_v v; try_aend4_vF13 v;
    lin3s2_level0.try_L0; lin3s2_ax.try_AX; lin3s2_frame.try_frame lin3s2_f1.tbl1; try_train_v13 v; try_traing_v13 v;
    try_fdesc13_vA v; try_contact_v v; try_contact0_v v; try_iterV_v v; lin3s4_guard.try_identG;
    try_sweep3F; try_absorb8F_w lin3s5_absorb.fuA lin3s5_absorb.fuL v ].
Definition ms48 (v : lmv) : list mac := msPre48 v ++ try_resume13 v :: msPost v.
Theorem ms48_first v c i : firstM (ms48 v) i c = firstM (ms47 v) i c.
Proof.
  apply firstM_ext. unfold ms48, ms47, msPre48, msPre47. cbn [app].
  repeat (apply Forall2_cons; [match goal with
                               | |- try_fdesc13_vA _ _ = _ => apply try_fdesc13_vA_eq
                               | |- _ => reflexivity
                               end|]).
  apply Forall2_nil.
Qed.
Definition moveG4 (g : lmv -> bool) (c : rcfg) : option (nat * (rcfg * N)) :=
  match mklmv c with
  | Some v =>
    if g v then None else
    match firstM (ms48 v) 0 c with
    | Some r => Some r
    | None => match move9_v v c with Some r => Some (99, r) | None => None end
    end
  | None => moveL ms39F c
  end.
Theorem moveG4_eq g c : moveG4 g c = moveG3 g c.
Proof. unfold moveG4, moveG3. destruct (mklmv c) as [v|]; [|reflexivity]. rewrite ms48_first. reflexivity. Qed.
Definition guardLA (lim : N) (v : lmv) : bool := (bigFD v || bigCH v || bigFFTA lim v)%bool.
Lemma guardLA_eq lim v : guardLA lim v = guardL lim v.
Proof. unfold guardLA, guardL. rewrite bigFFTA_eq. reflexivity. Qed.
Definition moveSLA (lim : N) (sc : scfg) : option (nat * (scfg * N)) :=
  let '(c, Z) := sc in
  match Z with
  | [] => match moveG4 (guardLA lim) c with Some (j, (c', k)) => Some (j, ((c', []), k)) | None => None end
  | _ =>
    if smallZ Z then
      match moveG4 (guardLA lim) (appR c (matI Z)) with Some (j, (c', k)) => Some (j, ((c', []), k)) | None => None end
    else firstS msS 200 sc
  end.
Lemma moveG4_guard lim c : moveG4 (guardLA lim) c = moveG3 (guardL lim) c.
Proof.
  rewrite moveG4_eq. unfold moveG3. destruct (mklmv c) as [v|]; [|reflexivity]. rewrite guardLA_eq. reflexivity.
Qed.
Theorem moveSLA_eq lim sc : moveSLA lim sc = moveSL lim sc.
Proof.
  destruct sc as [c Z]. unfold moveSLA, moveSL. destruct Z as [|z Z0]; [rewrite (moveG4_guard lim c); reflexivity|].
  destruct (smallZ (z :: Z0)); [rewrite (moveG4_guard lim (appR c (matI (z :: Z0)))); reflexivity | reflexivity].
Qed.
Theorem moveSLA_sound lim sc j sc' k : moveSLA lim sc = Some (j, (sc', k)) -> LB (sden sc) (sden sc') k.
Proof. rewrite moveSLA_eq. apply moveSL_sound. Qed.
