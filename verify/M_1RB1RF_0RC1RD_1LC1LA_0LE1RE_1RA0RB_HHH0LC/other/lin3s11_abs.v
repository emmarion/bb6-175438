From BusyCoq Require BB62.
From L3 Require lin3c3_marker lin3e0_fastphi lin3s2_ax lin3s2_f1 lin3s2_frame lin3s2_level0 lin3s4_guard lin3s4_ret2 lin3s4_sweep3 lin3s5_absorb lin3s5_child lin3s7_child.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r_round lin3b2_rle lin3b2_sim lin3b2_fast lin3s4_sim lin3s10_phi lin3s10_core lin3s10_lm lin3s10_sim.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Definition jumpF3C (fu : nat) (F : fam) (s G : N) (PS : list nat * tailT) (dh : Z * Z) : N * (list nat * tailT) :=
  if (G <=? 8)%N then (0%N, PS) else
  let c0 := lin3s5_absorb.cellsQ PS in
  let k := N.min s (Z.to_N ((Z.of_N G - 2 - fst dh) / 3)) in
  let PSk := phiFNC F (s - k) in
  let u := (3 * k + N.of_nat (lin3s5_absorb.cellsQ PSk) - N.of_nat c0)%N in
  if ((u <=? G) && (G - u <=? 2))%N%bool then (k, PSk)
  else let k' := jumpFC fu F s G in (k', phiFNC F (s - k')).
Lemma jumpF3C_eq fu F s G PS dh : jumpF3C fu F s G PS dh = lin3s5_absorb.jumpF3 fu F s G PS dh.
Proof. unfold jumpF3C, lin3s5_absorb.jumpF3. cbv zeta. rewrite !phiFNC_eq, jumpFC_eq. reflexivity. Qed.
Definition checkAtC (F2 : fam) (s2 : N) (Y : list rt) (T' : tailT) : option (list nat * tailT) :=
  if (famOKb F2 && N.leb s2 (lin3e0_fastphi.maxSNW F2))%bool then
    let PS := phiFNC F2 s2 in
    if (rts_eqb Y (enc (fst PS)) && tail_eqb T' (snd PS))%bool then Some PS else None
  else None.
Lemma checkAtC_eq F2 s2 Y T' : checkAtC F2 s2 Y T' = lin3s5_absorb.checkAt F2 s2 Y T'.
Proof. unfold checkAtC, lin3s5_absorb.checkAt. rewrite phiFNC_eq. reflexivity. Qed.
Definition canonPC (F : fam) (r : N) (cr : Z) (Y : list rt) (T' : tailT) : option (fam * N * (list nat * tailT) * Z) :=
  let fb := match canonF3C Y T' with
            | Some (F2, s2, PS2) => Some (F2, s2, PS2, (4 * Z.of_N r - Z.of_N s2 + 2)%Z)
            | None => None
            end in
  match F with
  | FO P Tq =>
    let s2p := Z.to_N (4 * Z.of_N r - cr) in
    match checkAtC (FO (S P) Tq) s2p Y T' with
    | Some PS2 => Some (FO (S P) Tq, s2p, PS2, (cr + 2)%Z)
    | None => fb
    end
  | _ => fb
  end.
Lemma canonPC_eq F r cr Y T' : canonPC F r cr Y T' = lin3s5_absorb.canonP F r cr Y T'.
Proof.
  unfold canonPC, lin3s5_absorb.canonP, lin3s5_absorb.canonFB. cbv zeta. rewrite canonF3C_eq.
  destruct F; try reflexivity. rewrite checkAtC_eq. reflexivity.
Qed.
Definition absorbStep3C (fu : nat) (F : fam) (s : N) (PS : list nat * tailT) (dh : Z * Z) (R : list run)
  : option (N * fam * N * (list nat * tailT) * (Z * Z) * list run) :=
  match R with
  | (S0, G) :: (S1, m) :: (S0, H) :: R' =>
    if N.eqb m 6 then
    let '(k, PSk) := jumpF3C fu F s G PS dh in
    let cPk := lin3s5_absorb.cellsQ PSk in
    let cP := lin3s5_absorb.cellsQ PS in
    let u := (3 * k + N.of_nat cPk - N.of_nat cP)%N in
    if (N.leb k s && N.leb u G && N.leb (G - u) 8)%bool then
      match lin3c3_marker.mcontact (enc (fst PSk)) (snd PSk) (N.to_nat (G - u)) with
      | Some (Y, T', c) =>
        if N.leb (N.of_nat c) H then
          match canonPC F (s - k) (snd dh) Y T' with
          | Some (F2, s2, PS2, cr') =>
              Some ((3 * k + 3)%N, F2, s2, PS2, ((Z.of_nat cPk - Z.of_nat cP)%Z, cr'),
                    pushn S0 (H - N.of_nat c) R')
          | None => None
          end
        else None
      | None => None
      end
    else None
    else None
  | _ => None
  end.
Lemma absorbStep3C_eq fu F s PS dh R : absorbStep3C fu F s PS dh R = lin3s5_absorb.absorbStep3 fu F s PS dh R.
Proof.
  unfold absorbStep3C, lin3s5_absorb.absorbStep3. destruct R as [|[[] G] [|[[] m] [|[[] H] R']]]; try reflexivity.
  destruct (N.eqb m 6); [|reflexivity]. rewrite jumpF3C_eq.
  destruct (lin3s5_absorb.jumpF3 fu F s G PS dh) as [k PSk]. cbv zeta.
  destruct (_ && _ && _)%bool; [|reflexivity].
  destruct (lin3c3_marker.mcontact _ _ _) as [[[Y T'] c]|]; [|reflexivity].
  destruct (N.leb (N.of_nat c) H); [|reflexivity]. rewrite canonPC_eq. reflexivity.
Qed.
Fixpoint absorbLoop8D (fu fuel : nat) (Fm : fam) (s : N) (a : option lin3s7_child.fstate) (n : N) (R : list run)
  (st : nat) : fam * N * N * list run * nat :=
  match fuel with
  | O => (Fm, s, n, R, st)
  | S f =>
    match absOC Fm a R with
    | Some (inc, F2, s2, a2, R2) => absorbLoop8D fu f F2 s2 (Some a2) (n + inc)%N R2 (S st)
    | None =>
      match absorbStep3C fu Fm s (phiFNC Fm s) ((-2)%Z, 0%Z) R with
      | Some (inc, F2, s2, _, _, R2) => absorbLoop8D fu f F2 s2 (anaAC F2 s2) (n + inc)%N R2 (S st)
      | None => (Fm, s, n, R, st)
      end
    end
  end.
Lemma absorbLoop8D_eq fu fuel : forall Fm s a n R st,
  absorbLoop8D fu fuel Fm s a n R st = absorbLoop8C fu fuel Fm s a n R st.
Proof.
  induction fuel as [|f IH]; intros Fm s a n R st; [reflexivity|]. cbn [absorbLoop8D absorbLoop8C].
  destruct (absOC Fm a R) as [[[[[inc F2] s2] a2] R2]|]; [apply IH|].
  rewrite absorbStep3C_eq.
  destruct (lin3s5_absorb.absorbStep3 _ _ _ _ _ R) as [[[[[[inc F2] s2] x] y] R2]|]; [apply IH|reflexivity].
Qed.
Definition try_absorb8F_w (fu fuel : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (Fm, sm) =>
    if (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm))%bool then
    let PS := phiv (vphi v) Fm sm in
    if (list_nat_eqb (vDg v) (fst PS) && tail_eqb (vT v) (snd PS))%bool then
      match absorbLoop8D fu fuel Fm sm (anaAC Fm sm) (vn v) (vR v) 0 with
      | (F', s', n', R', O) => None
      | (F', s', n', R', S _) => let PS' := phiFNC F' s' in Some (lm_out (vL0 v) n' (enc (fst PS')) (snd PS') R', 0%N)
      end
    else None
    else None
  | None => None
  end.
Lemma try_absorb8F_w_eq fu fuel v c : try_absorb8F_w fu fuel v c = try_absorb8F_v fu fuel v c.
Proof.
  unfold try_absorb8F_w, try_absorb8F_v. destruct (vdec v) as [[Fm sm]|]; [|reflexivity].
  destruct (_ && _)%bool; [|reflexivity]. destruct (_ && _)%bool; [|reflexivity].
  rewrite absorbLoop8D_eq. reflexivity.
Qed.
Definition ms41 (v : lmv) : list mac :=
  [ lin3s4_ret2.try_ret2; try_vdesc_v v; lin3s4_ret2.try_walkN2;
    try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v; try_bcovf_v v; try_reent_v v; try_beven_v v;
    try_chain9V_v v;
    try_death3_v v; try_aend4_v v;
    lin3s2_level0.try_L0; lin3s2_ax.try_AX; lin3s2_frame.try_frame lin3s2_f1.tbl1; try_train_v v; try_traing_v v;
    try_fdesc13_v v; try_contact_v v; try_contact0_v v; try_iterV_v v; lin3s4_guard.try_identG;
    lin3s4_sweep3.try_sweep3; try_absorb8F_w lin3s5_absorb.fuA lin3s5_absorb.fuL v; try_resume1_v v; try_vdesc2_v v;
    try_ddj_v v; try_junc_v v; try_win_v v; try_loc_v v ].
Theorem ms41_first v c i : firstM (ms41 v) i c = firstM (ms40 v) i c.
Proof.
  apply firstM_ext. unfold ms41, ms40.
  repeat (apply Forall2_cons; [match goal with
                               | |- try_absorb8F_w _ _ _ _ = _ => apply try_absorb8F_w_eq
                               | |- _ => reflexivity
                               end|]).
  apply Forall2_nil.
Qed.
