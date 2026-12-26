From BusyCoq Require BB62.
From L3 Require lin3m3_beven lin3m3_ovf lin3m3_reent lin3r3_macro lin3r4_loc lin3r4_win lin3s4_aend lin3s4_contact0 lin3s4_guard lin3s4_ret2 lin3s4_traing lin3s5_resume lin3s5_vdesc lin3s6_dd lin3s6_guard lin3s6_kd lin3s8_absorb lin3s9_chain lin3s9_child lin3s9_flev.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3s2_train lin3s2_level0 lin3s2_ax lin3s2_frame lin3s2_f1 lin3s3_vdesc lin3s3_contact lin3s4_sim lin3s4_sweep3 lin3s9_sim.
From Coq Require Import List Arith Lia NArith PArith.
Import ListNotations.
Fixpoint swp3S (R : list run) : option (list nat * N * list run) :=
  match R with
  | (S1, a) :: (S0, g) :: R' =>
    if (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool then
      let m := N.to_nat (a / 3 - 1) in
      if N.eqb g 1 then
        match R' with
        | (S1, _) :: _ => match swp3S R' with
                          | Some (ms, g2, R2) => Some (m :: ms, g2, R2)
                          | None => Some ([m], g, R') end
        | _ => Some ([m], g, R')
        end
      else if N.ltb 1 g then Some ([m], g, R') else None
    else None
  | _ => None
  end.
Lemma swp3_S n : forall R, length R <= n -> swp3 n R = swp3S R.
Proof.
  induction n as [|n IH]; intros R HL.
  - destruct R; [reflexivity|cbn in HL; lia].
  - destruct R as [|[[] a] [|[[] g] R']]; try reflexivity.
    cbn [swp3 swp3S]. cbn [length] in HL.
    destruct (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool; [|reflexivity].
    destruct (N.eqb g 1); [|reflexivity].
    destruct R' as [|[[] a1] R2]; try reflexivity.
    rewrite IH by (cbn [length] in *; lia). reflexivity.
Qed.
Definition try_sweep3F (c : rcfg) : option (rcfg * N) :=
  match c with
  | (B, LL, S0, RR) =>
    match swp3S RR with
    | Some (ms, g, R') => Some ((B, pushOuts ms LL, S0, pushn S0 (g - 1) R'), N.of_nat (cnt ms))
    | None => None
    end
  | _ => None
  end.
Theorem try_sweep3F_eq c : try_sweep3F c = try_sweep3 c.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity. cbn [try_sweep3F try_sweep3].
  rewrite (swp3_S (length RR) RR (le_n _)). reflexivity.
Qed.
Definition ms39F : list mac :=
  [ lin3s4_ret2.try_ret2; try_vdesc; lin3s4_ret2.try_walkN2;
    lin3s9_child.try_child10; lin3m3_ovf.try_bcovf; lin3m3_reent.try_reent; lin3m3_beven.try_beven;
    lin3s9_chain.try_chain9V;
    lin3s6_kd.try_death3; lin3s4_aend.try_aend4;
    try_L0; try_AX; try_frame tbl1; try_train; lin3s4_traing.try_traing;
    lin3s9_flev.try_fdesc13; try_contact; lin3s4_contact0.try_contact0; lin3s6_guard.try_iterV; lin3s4_guard.try_identG; try_sweep3F; lin3s8_absorb.try_absorb8; lin3s5_resume.try_resume1; lin3s5_vdesc.try_vdesc2; lin3s6_dd.try_ddj; lin3r3_macro.try_junc; lin3r4_win.try_win; lin3r4_loc.try_loc ].
Lemma firstM_ext2 c : forall l1 l2 i, Forall2 (fun f g : mac => f c = g c) l1 l2 -> firstM l1 i c = firstM l2 i c.
Proof.
  intros l1 l2 i H. revert i. induction H as [|f g l1 l2 Hfg _ IH]; intro i; [reflexivity|].
  cbn [firstM]. rewrite Hfg. destruct (g c); [reflexivity|]. apply IH.
Qed.
Theorem ms39F_first c i : firstM ms39F i c = firstM ms39 i c.
Proof.
  apply firstM_ext2. unfold ms39F, ms39.
  repeat (apply Forall2_cons; [match goal with
                               | |- try_sweep3F _ = _ => apply try_sweep3F_eq
                               | |- _ => reflexivity
                               end|]).
  apply Forall2_nil.
Qed.
Theorem moveL_ms39F c : moveL ms39F c = moveL ms39 c.
Proof. unfold moveL. rewrite ms39F_first. reflexivity. Qed.
