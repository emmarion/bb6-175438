From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: text and proofs of lin3z04_abs.v over the word map lin3z09_blk.blkY (constant work per letter); same theorems.
   For L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s19_end lin3s20_front lin3s20_junc lin3s21_fold.
From L3 Require Import lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_chain lin3s14_fb lin3s14_sim lin3s16_sim lin3s17_sim lin3s18_vdesc lin3s15_sim.
From L3 Require Import lin3r_rules lin3b2_walk lin3b2_shift lin3s11_sim lin3s11_chain lin3s13_ms48 lin3r_round lin3t_round lin3k_phi lin3b2_fast.
From L3 Require lin3s4_ident lin3s4_iter lin3s10_core lin3s10_phi lin3e4_loc lin3e4_memo scout1_wlift lin3m3_chain lin3r17_abs lin3s16_abs lin3s16_ctrain lin3e11_left lin3s15_lift lin3s11_abs lin3s5_absorb lin3r4_loc lin3s12_sim lin3s12_sweep lin3s4_sweep3 lin3s6_guard lin3r4_win lin3r3_macro lin3s3_vdesc lin3s3_ret lin3e0_sim lin3e1b_sim8 lin3e1b_sim9 lin3e1b_fastphi2 lin3s5_vdesc lin3s8_chain lin3s9_chain lin3s9_fresh lin3s9_flev lin3s9_tok lin3s14_ffast lin3s14_fdesc lin3s2_train lin3s9_uo lin3s5_chain.
From L3 Require Import lin3s17_cross lin3t_rules lin3e12_ret lin3e17_ret lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e20_zone lin3e20_asc lin3e11_left.
From L3 Require Import lin3s22_ident lin3s13_fdacc lin3s22_once lin3e44_reach lin3e46_kern lin3e46_reach lin3e47_chain lin3e47_frame.
From L3 Require Import lin3s14_ffast lin3s14_fdesc lin3s11_train.
From L3 Require lin3c4_cdiv.
From L3 Require Import lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3z09_reg.
Set Warnings "-abstract-large-number".
From L3 Require Import lin3s10_core lin3s11_abs lin3s22_once lin3e47_fast lin3c6_fast lin3c6_eng lin3z09_blk.
From L3 Require Import lin3z09_h2 lin3z09_fin.
From L3 Require lin3c3_marker lin3s10_abs lin3s8_absorb.


Definition jumpF3H (fu : nat) (F : fam) (s G : N) (PS : list nat * tailT) (dh : Z * Z) : N * (list nat * tailT) :=
  if (G <=? 8)%N then (0%N, PS) else
  let c0 := lin3s5_absorb.cellsQ PS in
  let k := N.min s (Z.to_N ((Z.of_N G - 2 - fst dh) / 3)) in
  let PSk := phiFNH2 F (s - k) in
  let u := (3 * k + N.of_nat (lin3s5_absorb.cellsQ PSk) - N.of_nat c0)%N in
  if ((u <=? G) && (G - u <=? 2))%N%bool then (k, PSk)
  else let k' := jumpFH fu F s G in (k', phiFNH2 F (s - k')).
Lemma jumpF3H_eq fu F s G PS dh : jumpF3H fu F s G PS dh = lin3s5_absorb.jumpF3 fu F s G PS dh.
Proof. unfold jumpF3H, lin3s5_absorb.jumpF3. cbv zeta. rewrite !phiFNH2_eq, jumpFH_eq. reflexivity. Qed.

Definition checkAtH (F2 : fam) (s2 : N) (Y : list rt) (T' : tailT) : option (list nat * tailT) :=
  if (famOKb F2 && N.leb s2 (lin3e0_fastphi.maxSNW F2))%bool then
    let PS := phiFNH2 F2 s2 in
    if (rts_eqb Y (enc (fst PS)) && tail_eqb T' (snd PS))%bool then Some PS else None
  else None.
Lemma checkAtH_eq F2 s2 Y T' : checkAtH F2 s2 Y T' = lin3s5_absorb.checkAt F2 s2 Y T'.
Proof. unfold checkAtH, lin3s5_absorb.checkAt. rewrite phiFNH2_eq. reflexivity. Qed.

Definition canonPH (F : fam) (r : N) (cr : Z) (Y : list rt) (T' : tailT) : option (fam * N * (list nat * tailT) * Z) :=
  let fb := match canonF3H Y T' with
            | Some (F2, s2, PS2) => Some (F2, s2, PS2, (4 * Z.of_N r - Z.of_N s2 + 2)%Z)
            | None => None
            end in
  match F with
  | FO P Tq =>
    let s2p := Z.to_N (4 * Z.of_N r - cr) in
    match checkAtH (FO (S P) Tq) s2p Y T' with
    | Some PS2 => Some (FO (S P) Tq, s2p, PS2, (cr + 2)%Z)
    | None => fb
    end
  | _ => fb
  end.
Lemma canonPH_eq F r cr Y T' : canonPH F r cr Y T' = lin3s5_absorb.canonP F r cr Y T'.
Proof.
  unfold canonPH, lin3s5_absorb.canonP, lin3s5_absorb.canonFB. cbv zeta. rewrite canonF3H_eq.
  destruct F; try reflexivity. rewrite checkAtH_eq. reflexivity.
Qed.

Definition absorbStep3H (fu : nat) (F : fam) (s : N) (PS : list nat * tailT) (dh : Z * Z) (R : list run)
  : option (N * fam * N * (list nat * tailT) * (Z * Z) * list run) :=
  match R with
  | (S0, G) :: (S1, m) :: (S0, H) :: R' =>
    if N.eqb m 6 then
    let '(k, PSk) := jumpF3H fu F s G PS dh in
    let cPk := lin3s5_absorb.cellsQ PSk in
    let cP := lin3s5_absorb.cellsQ PS in
    let u := (3 * k + N.of_nat cPk - N.of_nat cP)%N in
    if (N.leb k s && N.leb u G && N.leb (G - u) 8)%bool then
      match lin3c3_marker.mcontact (enc (fst PSk)) (snd PSk) (N.to_nat (G - u)) with
      | Some (Y, T', c) =>
        if N.leb (N.of_nat c) H then
          match canonPH F (s - k) (snd dh) Y T' with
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
Lemma absorbStep3H_eq fu F s PS dh R : absorbStep3H fu F s PS dh R = lin3s5_absorb.absorbStep3 fu F s PS dh R.
Proof.
  unfold absorbStep3H, lin3s5_absorb.absorbStep3. destruct R as [|[[] G] [|[[] m] [|[[] H] R']]]; try reflexivity.
  destruct (N.eqb m 6); [|reflexivity]. rewrite jumpF3H_eq.
  destruct (lin3s5_absorb.jumpF3 fu F s G PS dh) as [k PSk]. cbv zeta.
  destruct (_ && _ && _)%bool; [|reflexivity].
  destruct (lin3c3_marker.mcontact _ _ _) as [[[Y T'] c]|]; [|reflexivity].
  destruct (N.leb (N.of_nat c) H); [|reflexivity]. rewrite canonPH_eq. reflexivity.
Qed.
Lemma absorbStep3HC fu F s dh R : absorbStep3H fu F s (phiFNH2 F s) dh R = absorbStep3C fu F s (lin3s10_phi.phiFNC F s) dh R.
Proof. rewrite absorbStep3H_eq, absorbStep3C_eq, phiFNH2_eq, lin3s10_phi.phiFNC_eq. reflexivity. Qed.

Definition anaAH (Fm : fam) (s : N) : option lin3s7_child.fstate :=
  match lin3s8_absorb.famPT Fm with
  | Some P =>
    let LP := lin3e0_fastphi.LpF P in
    let V := (s + 1)%N in
    let xr := match Fm with
              | FO _ _ => if (V <=? LP)%N then (true, (V - 1)%N) else (false, (V - LP - 1)%N)
              | _ => (true, V)
              end in
    let xm := fst xr in let rho := snd xr in
    if ((rho <? LP)%N && (lin3s8_absorb.vOf Fm xm LP rho =? V)%N && Nat.leb 2 P)%bool then
      let W := blkY P rho in
      if (lin3s7_blk.nfb (removelast W) && lin3s8_absorb.isDp (last W pA))%bool
      then Some (LP, xm, rho, lin3s7_blk.sD W, pDp) else None
    else None
  | None => None
  end.
Lemma anaAH_eq Fm s : anaAH Fm s = anaAC Fm s.
Proof.
  rewrite anaAC_eq. unfold anaAH, lin3s8_absorb.anaA. destruct (lin3s8_absorb.famPT Fm); [|reflexivity]. cbv zeta. rewrite !blkY_W2. reflexivity.
Qed.

Lemma absOD_C Fm a R : lin3c4_cdiv.absOD Fm a R = absOC Fm a R.
Proof. destruct a as [a0|]; [|reflexivity]. cbn [lin3c4_cdiv.absOD absOC]. rewrite lin3c4_cdiv.absFD_eq, absFC_eq. reflexivity. Qed.

Fixpoint absorbLoop8H (fu fuel : nat) (Fm : fam) (s : N) (a : option lin3s7_child.fstate) (n : N) (R : list run)
  (st : nat) : fam * N * N * list run * nat :=
  match fuel with
  | O => (Fm, s, n, R, st)
  | S f =>
    match lin3c4_cdiv.absOD Fm a R with
    | Some (inc, F2, s2, a2, R2) => absorbLoop8H fu f F2 s2 (Some a2) (n + inc)%N R2 (S st)
    | None =>
      match absorbStep3H fu Fm s (phiFNH2 Fm s) ((-2)%Z, 0%Z) R with
      | Some (inc, F2, s2, _, _, R2) => absorbLoop8H fu f F2 s2 (anaAH F2 s2) (n + inc)%N R2 (S st)
      | None => (Fm, s, n, R, st)
      end
    end
  end.
Lemma absorbLoop8H_eq fu fuel : forall Fm s a n R st,
  absorbLoop8H fu fuel Fm s a n R st = absorbLoop8D fu fuel Fm s a n R st.
Proof.
  induction fuel as [|f IH]; intros Fm s a n R st; [reflexivity|]. cbn [absorbLoop8H absorbLoop8D]. rewrite absOD_C.
  destruct (absOC Fm a R) as [[[[[inc F2] s2] a2] R2]|]; [apply IH|].
  rewrite absorbStep3HC.
  destruct (absorbStep3C _ _ _ _ _ R) as [[[[[[inc F2] s2] x] y] R2]|]; [|reflexivity].
  rewrite anaAH_eq. apply IH.
Qed.

Definition trainStepAD (F : fam) (a : fstate) (p0 k : nat) : option (N * fam * N * fstate) :=
  let '(LP, xm, rho, Dv, b) := a in
  if (isAbsFam F && Nat.leb 2 (fsP F) && isDp b && trainChkND (fsP F) (3 * rho - Dv) Dv pDp (S p0) (S k))%bool then
    let '(rho', Dv') := regStateF (fsP F) rho Dv pDp (S p0) (S k) in
    let F' := famSn (S k) F in
    let LP' := lin3e0_fastphi.LpF (fsP F + S k) in
    Some ((gS2C (S p0) (S k) + Dv - Dv' - bD pDp)%N, F', (vOf F' xm LP' rho' - 1)%N, (LP', xm, rho', Dv', pDp))
  else None.
Lemma trainStepAD_eq F a p0 k : trainStepAD F a p0 k = lin3r17_abs.trainStepA F a p0 k.
Proof. destruct a as [[[[LP xm] rho] Dv] b]. unfold trainStepAD, lin3r17_abs.trainStepA. rewrite trainChkND_eq. reflexivity. Qed.

Definition genStepAH (fu : nat) (F : fam) (s : N) (a : option fstate) (n : N) (R : list run) (Z : list titem) : option lin3r17_abs.sstA :=
  if len4 R then
    match lin3c4_cdiv.absOD F a R with
    | Some (inc, F2, s2, a2, R2) => Some (F2, s2, Some a2, (n + inc)%N, R2, Z, 1%nat)
    | None =>
      match absorbStep3H fu F s (phiFNH2 F s) ((-2)%Z, 0%Z) R with
      | Some (inc, F2, s2, _, _, R2) => Some (F2, s2, anaAH F2 s2, (n + inc)%N, R2, Z, 1%nat)
      | None => None
      end
    end
  else
    match unfold1 Z with
    | Some (rs, Z1) => Some (F, s, a, n, R ++ rs, Z1, 0%nat)
    | None => None
    end.
Lemma genStepAH_eq fu F s a n R Z : genStepAH fu F s a n R Z = lin3r17_abs.genStepA fu F s a n R Z.
Proof.
  unfold genStepAH, lin3r17_abs.genStepA. destruct (len4 R); [|reflexivity]. rewrite absOD_C.
  destruct (absOC F a R) as [[[[[inc F2] s2] a2] R2]|]; [reflexivity|]. rewrite absorbStep3HC.
  destruct (absorbStep3C _ _ _ _ _ R) as [[[[[[inc F2] s2] x] y] R2]|]; [|reflexivity]. rewrite anaAH_eq. reflexivity.
Qed.
Definition sstepAH (fu : nat) (F : fam) (s : N) (a : option fstate) (n : N) (R : list run) (Z : list titem) : option lin3r17_abs.sstA :=
  match Z, R, a with
  | TReg p0 M :: Z', [(S0, G); (S1, six)], Some a0 =>
    if ((six =? 6)%N && (G + 4 =? 6 * lin3e0_fastphi.LpF (S p0))%N && Nat.leb 1 M)%bool then
      let k := Nat.min (M - 1) p0 in
      match trainStepAD F a0 p0 k with
      | Some (inc, F2, s2, a2) =>
        Some (F2, s2, Some a2, (n + inc)%N, [(S0, (6 * LpN (p0 - k) - 4)%N); (S1, 6%N)],
              TReg (Nat.pred (p0 - k)) (M - k - 1) :: Z', 1%nat)
      | None => genStepAH fu F s a n R Z
      end
    else genStepAH fu F s a n R Z
  | _, _, _ => genStepAH fu F s a n R Z
  end.
Lemma sstepAH_eq fu F s a n R Z : sstepAH fu F s a n R Z = lin3r17_abs.sstepA fu F s a n R Z.
Proof.
  unfold sstepAH, lin3r17_abs.sstepA.
  repeat match goal with |- context [genStepAH ?f ?a ?b ?c ?d ?e ?g] => rewrite (genStepAH_eq f a b c d e g) end.
  destruct Z as [|[r|p0 M] Z']; try reflexivity.
  destruct R as [|[[] G] [|[[] six] [|r3 R3]]]; try reflexivity. destruct a as [a0|]; [|reflexivity].
  cbv zeta. rewrite trainStepAD_eq. reflexivity.
Qed.
Fixpoint absLoopSH (fu fuel : nat) (F : fam) (s : N) (a : option fstate) (n : N) (R : list run) (Z : list titem)
  (st : nat) : fam * N * N * list run * list titem * nat :=
  match fuel with
  | O => (F, s, n, R, Z, st)
  | S fl =>
    match Z with
    | [] => let '(F', s', n', R', st') := absorbLoop8H fu fl F s a n R st in (F', s', n', R', [], st')
    | _ =>
      match sstepAH fu F s a n R Z with
      | Some (F2, s2, a2, n2, R2, Z2, d) => absLoopSH fu fl F2 s2 a2 n2 R2 Z2 (d + st)
      | None => (F, s, n, R, Z, st)
      end
    end
  end.
Lemma absLoopSH_eq fu fuel : forall F s a n R Z st, absLoopSH fu fuel F s a n R Z st = lin3r17_abs.absLoopS fu fuel F s a n R Z st.
Proof.
  induction fuel as [|fl IH]; intros F s a n R Z st; [reflexivity|]. cbn [absLoopSH lin3r17_abs.absLoopS].
  rewrite sstepAH_eq. destruct Z as [|z Z'].
  - rewrite absorbLoop8H_eq. reflexivity.
  - destruct (lin3r17_abs.sstepA fu F s a n R (z :: Z')) as [[[[[[[F2 s2] a2] n2] R2] Z2] d]|]; [apply IH|reflexivity].
Qed.
Definition absorbSvH (v : lmv) : smac := fun sc =>
  let '(c, Z) := sc in
    match vdec v with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
        match absLoopSH lin3s5_absorb.fuA lin3s5_absorb.fuL Fm sm (anaAH Fm sm) (vn v) (vR v) Z 0 with
        | (F', s', n', R', Z', O) => None
        | (F', s', n', R', Z', S _) =>
          let PS := phiFNH2 F' s' in Some ((outY (vL0 v) n' (fst PS) (snd PS) R', Z'), 0%N)
        end
      else None
    | None => None
    end.
Lemma absorbSvH_eq v sc : absorbSvH v sc = absorbSv v sc.
Proof.
  destruct sc as [c Z]. unfold absorbSvH, absorbSv. destruct (vdec v) as [[Fm sm]|]; [|reflexivity].
  destruct (_ && _ && _ && _)%bool; [|reflexivity]. rewrite absLoopSH_eq, anaAH_eq.
  destruct (lin3r17_abs.absLoopS _ _ Fm sm _ (vn v) (vR v) Z 0) as [[[[[F' s'] n'] R'] Z'] [|st]]; [reflexivity|].
  cbv zeta. rewrite ?outY_eq, phiFNH2_eq, lin3s10_phi.phiFNC_eq. reflexivity.
Qed.
Definition e437H : lsmac := fo (liftSLvW2 absorbSvH).
Lemma e437H_eq x : e437H x = ent 64 437 x.
Proof.
  change (ent 64 437 x) with (fo absT x). unfold e437H. apply fo_ext. unfold absT. apply liftSLvW2_eq. exact absorbSvH_eq.
Qed.
Lemma e437H_sound : LSound e437H.
Proof. intros x y k H. rewrite e437H_eq in H. exact (proj1 (ent_FM 64 437) _ _ _ H). Qed.
