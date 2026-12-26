From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3s2_ax lin3s2_f1 lin3s2_frame lin3s2_level0 lin3s4_guard lin3s4_ret2 lin3s5_absorb lin3s5_child lin3s9_flev.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_core lin3s10_lm lin3s10_sim lin3s11_abs lin3s11_sim lin3s12_aend lin3s12_sweep.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition ms42 (v : lmv) : list mac :=
  [ lin3s4_ret2.try_ret2; try_vdesc_v v; lin3s4_ret2.try_walkN2;
    try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v; try_bcovf_v v; try_reent_v v; try_beven_v v;
    try_chain9V_v v;
    try_death3_v v; try_aend4_vF v;
    lin3s2_level0.try_L0; lin3s2_ax.try_AX; lin3s2_frame.try_frame lin3s2_f1.tbl1; try_train_v v; try_traing_v v;
    try_fdesc13_v v; try_contact_v v; try_contact0_v v; try_iterV_v v; lin3s4_guard.try_identG;
    try_sweep3F; try_absorb8F_w lin3s5_absorb.fuA lin3s5_absorb.fuL v; try_resume1_v v; try_vdesc2_v v;
    try_ddj_v v; try_junc_v v; try_win_v v; try_loc_v v ].
Theorem ms42_first v c i : firstM (ms42 v) i c = firstM (ms41 v) i c.
Proof.
  apply firstM_ext. unfold ms42, ms41.
  repeat (apply Forall2_cons; [match goal with
                               | |- try_aend4_vF _ _ = _ => apply try_aend4_vF_eq
                               | |- try_sweep3F _ = _ => apply try_sweep3F_eq
                               | |- _ => reflexivity
                               end|]).
  apply Forall2_nil.
Qed.
Definition bigCH (v : lmv) : bool :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (Nat.ltb 40000 Pb && tail_eqb (vT v) tE && tail_eqb T' tE)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (rle_cells (lin3s10_core.WOvC Pb)) R1 with
      | Some ((S0, _) :: _) =>
        match lin3s5_child.genHead lin3s5_child.fuS (Pb - 1) rho gbc with
        | Some hd => match lin3s5_child.childChkHead (Pb - 1) rho gbc hd with Some _ => true | None => false end
        | None => false
        end
      | _ => false
      end
    | _ => false
    end
    else false
  | _ => false
  end.
Fixpoint fdBits (fuel q : nat) (T : tailT) (s G bits : N) : N :=
  match fuel with
  | O => bits
  | S f =>
    if Nat.leb 2 q then
      match lin3s9_flev.flevel10 q T s G with
      | Some b => let bits' := (bits + N.of_nat (2 * q + 3))%N in
                  if N.ltb 2147483648 bits' then bits'
                  else fdBits f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N (G - b)%N bits'
      | None => bits
      end
    else bits
  end.
Definition bigFF (v : lmv) : bool :=
  match vdec v, vR v with
  | Some (FO q _, s), (S0, G) :: _ =>
    if (Nat.ltb 4096 q && (tail_eqb (vT v) tE || tail_eqb (vT v) t1))%bool
    then N.ltb 2147483648 (fdBits q q (vT v) s G 0) else false
  | _, _ => false
  end.
Definition move42 (c : rcfg) : option (nat * (rcfg * N)) :=
  match mklmv c with
  | Some v =>
    if (bigFD v || bigCH v || bigFF v)%bool then None else
    match firstM (ms42 v) 0 c with
    | Some r => Some r
    | None => match move9_v v c with Some r => Some (99, r) | None => None end
    end
  | None => moveL ms39F c
  end.
Lemma move42_eq c r : move42 c = Some r -> move41 c = Some r.
Proof.
  unfold move42, move41. destruct (mklmv c) as [v|]; [|rewrite moveL_ms39F; exact (fun h => h)].
  destruct (bigFD v); [intro H; discriminate H|]. cbn [orb].
  destruct (bigCH v || bigFF v)%bool; [intro H; discriminate H|].
  rewrite ms42_first. exact (fun h => h).
Qed.
Theorem move42_sound c j c' k : move42 c = Some (j, (c', k)) -> LB (denote c) (denote c') k.
Proof. intro H. exact (move41_sound _ _ _ _ (move42_eq _ _ H)). Qed.
