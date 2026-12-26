From L3 Require lin3s2_ax lin3s2_f1 lin3s2_frame lin3s2_level0 lin3s4_guard lin3s4_ret2 lin3s5_absorb lin3s5_child.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s10_sim lin3s11_abs lin3s11_tape lin3s11_sim lin3s12_sweep lin3s12_sim lin3s13_resume lin3s13_guard lin3s13_konst lin3s13_ms46 lin3s13_reent.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition msPre47 (v : lmv) : list mac :=
  [ lin3s4_ret2.try_ret2; try_vdesc_v v; lin3s4_ret2.try_walkN2;
    try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v; try_bcovf_v v; try_reent_v13 v; try_beven_v13 v;
    try_chain9V_v v;
    try_death3_v v; try_aend4_vF13 v;
    lin3s2_level0.try_L0; lin3s2_ax.try_AX; lin3s2_frame.try_frame lin3s2_f1.tbl1; try_train_v13 v; try_traing_v13 v;
    try_fdesc13_v v; try_contact_v v; try_contact0_v v; try_iterV_v v; lin3s4_guard.try_identG;
    try_sweep3F; try_absorb8F_w lin3s5_absorb.fuA lin3s5_absorb.fuL v ].
Definition ms47 (v : lmv) : list mac := msPre47 v ++ try_resume13 v :: msPost v.
Theorem ms47_first v c i : firstM (ms47 v) i c = firstM (ms46 v) i c.
Proof.
  apply firstM_ext. unfold ms47, ms46, msPre47, msPre46. cbn [app].
  repeat (apply Forall2_cons; [match goal with
                               | |- try_reent_v13 _ _ = _ => apply try_reent_v13_eq
                               | |- try_aend4_vF13 _ _ = _ => apply try_aend4_vF13_eq
                               | |- _ => reflexivity
                               end|]).
  apply Forall2_nil.
Qed.
Definition moveG3 (g : lmv -> bool) (c : rcfg) : option (nat * (rcfg * N)) :=
  match mklmv c with
  | Some v =>
    if g v then None else
    match firstM (ms47 v) 0 c with
    | Some r => Some r
    | None => match move9_v v c with Some r => Some (99, r) | None => None end
    end
  | None => moveL ms39F c
  end.
Theorem moveG3_eq g c : moveG3 g c = moveG2 g c.
Proof. unfold moveG3, moveG2. destruct (mklmv c) as [v|]; [|reflexivity]. rewrite ms47_first. reflexivity. Qed.
Definition guardL (lim : N) (v : lmv) : bool := (bigFD v || bigCH v || bigFFT lim v)%bool.
Definition moveSL (lim : N) (sc : scfg) : option (nat * (scfg * N)) :=
  let '(c, Z) := sc in
  match Z with
  | [] => match moveG3 (guardL lim) c with Some (j, (c', k)) => Some (j, ((c', []), k)) | None => None end
  | _ =>
    if smallZ Z then
      match moveG3 (guardL lim) (appR c (matI Z)) with Some (j, (c', k)) => Some (j, ((c', []), k)) | None => None end
    else firstS msS 200 sc
  end.
Theorem moveSL_sound lim sc j sc' k : moveSL lim sc = Some (j, (sc', k)) -> LB (sden sc) (sden sc') k.
Proof.
  assert (S3 : forall c j c' k, moveG3 (guardL lim) c = Some (j, (c', k)) -> LB (denote c) (denote c') k)
    by (intros c0 j0 c1 k0; rewrite moveG3_eq, moveG2_eq; apply moveG_sound).
  destruct sc as [c Z]. unfold moveSL.
  destruct Z as [|z Z0].
  - destruct (moveG3 (guardL lim) c) as [[j1 [c1 k1]]|] eqn:E; [|discriminate]. intro H. injection H as _ <- <-.
    rewrite !sden_nil. exact (S3 _ _ _ _ E).
  - destruct (smallZ (z :: Z0)).
    + destruct (moveG3 (guardL lim) (appR c (matI (z :: Z0)))) as [[j1 [c1 k1]]|] eqn:E; [|discriminate].
      intro H. injection H as _ <- <-. rewrite sden_nil. exact (S3 _ _ _ _ E).
    + apply (firstS_sound _ msS_sound).
Qed.
