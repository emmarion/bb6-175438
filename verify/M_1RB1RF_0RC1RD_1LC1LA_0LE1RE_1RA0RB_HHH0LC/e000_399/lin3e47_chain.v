From BusyCoq Require BB62 TM.
From L3 Require lin3c4_cdiv lin3e0_fastphi lin3e1b_fastphi2 lin3s10_blk lin3s10_core lin3s5_chain lin3s9_chain.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s7_blk lin3s7_child lin3s8_chain lin3s8_absorb lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3s10_lm lin3s11_tape lin3s11_frame lin3s11_train lin3s11_chain.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition blkH (P : nat) (rho : N) : list ps :=
  if Nat.ltb lin3e0_fastphi.K0 P then
    let ds0 := lin3e0_fastphi.digN (3 * rho + 1) in
    if Nat.leb (length ds0) (S P) then
      let ds := ds0 ++ repeat 0%N (S P - length ds0) in
      let jm := lin3e0_fastphi.fnz ds 0 in
      match lin3e1b_fastphi2.walkF (rev_append ds []) P jm (lin3e0_fastphi.lowv ds lin3e0_fastphi.K0) false 0 (P - lin3e0_fastphi.K0) (Nat.leb P jm) (P - jm) with
      | Some (ws, m, dl) => ws ++ blkN lin3e0_fastphi.K0 ((lin3e0_fastphi.Vm ds m lin3e0_fastphi.K0 - dl - 1) / 3)
      | None => lin3s10_blk.blkE P rho
      end
    else lin3s10_blk.blkE P rho
  else blkN P rho.
Lemma blkH_eq P rho : blkH P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof.
  assert (E : lin3s10_blk.blkE P rho = blkN P rho)
    by (rewrite lin3s10_blk.blkE_eq, lin3e1b_fastphi2.blkW2_eq; apply lin3e0_fastphi.blkW_eq).
  unfold blkH. rewrite E. exact eq_refl.
Qed.
Definition phiONH (P : nat) (s : N) : list nat :=
  if (s =? 0)%N then (2 :: 2 :: dg (blkH P (lin3e0_fastphi.LpF P - 1)) ++ [0])%nat
  else if (s <=? lin3e0_fastphi.LpF P)%N then (2 :: 1 :: dg (blkH P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkH P (s - lin3e0_fastphi.LpF P - 1)) ++ [0])%nat.
Definition phiVO_hwNH (P : nat) (s : N) : list nat * list ps :=
  if (s =? 0)%N then ([2%nat], blkH P (lin3e0_fastphi.LpF P - 1))
  else if (s <=? lin3e0_fastphi.LpF P)%N then ([1%nat], blkH P (s - 1)) else ([0%nat], blkH P (s - lin3e0_fastphi.LpF P - 1)).
Definition phiFNH (Fm : fam) (s : N) : list nat * tailT :=
  match Fm with
  | FE P T => ((2 :: dg (blkH P s) ++ [0])%nat, T)
  | FO P T => (phiONH P s, T)
  | FVE P => (vbody [] (blkH P s), vtail (blkH P s))
  | FVO P => (vbody (fst (phiVO_hwNH P s)) (snd (phiVO_hwNH P s)), vtail (snd (phiVO_hwNH P s)))
  end.
Theorem phiFNH_eq Fm s : phiFNH Fm s = lin3e1b_fastphi2.phiFNW2 Fm s.
Proof.
  destruct Fm as [P T|P T|P|P]; cbn [phiFNH lin3e1b_fastphi2.phiFNW2];
    unfold phiONH, phiVO_hwNH, lin3e1b_fastphi2.phiENW2, lin3e1b_fastphi2.phiONW2, lin3e1b_fastphi2.phiVENW2,
      lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2;
    rewrite ?blkH_eq; exact eq_refl.
Qed.
Definition winOKD (u : N) (j : nat) : bool :=
  negb (lin3c4_cdiv.rd u (2 * N.of_nat j) =? 3)%N && okb (lin3c4_cdiv.lowWD u j).
Lemma winOKD_eq u j : winOKD u j = winOK u j.
Proof. unfold winOKD, winOK. rewrite lin3c4_cdiv.rd4_eq, lin3c4_cdiv.lowWD_eq. exact eq_refl. Qed.
Definition winAnyD (nlo nhi : nat) (Dlo : N) (u : N) : bool :=
  existsb (fun j => validJ nlo nhi Dlo j && winOKD u j)
          [jl nhi; S (jl nhi); S (S (jl nhi)); S (S (S (jl nhi)))].
Lemma winAnyD_eq nlo nhi Dlo u : winAnyD nlo nhi Dlo u = winAny nlo nhi Dlo u.
Proof. unfold winAnyD, winAny. cbn [existsb]. rewrite !winOKD_eq. exact eq_refl. Qed.
Lemma forallb_ext' {A} (f g : A -> bool) l : (forall x, f x = g x) -> forallb f l = forallb g l.
Proof. intro H. induction l as [|a l IH]; [exact eq_refl|]. cbn [forallb]. rewrite H, IH. exact eq_refl. Qed.
Definition trainChkND (P : nat) (T0 D : N) (b : ps) (p0 M : nat) : bool :=
  let T0' := Z.of_N (T0 + bD b) in
  let Dlo := (D + 2 - bD b)%N in
  let J := Jw P M in
  (Nat.leb 1 M && Nat.leb M p0 && (2 * 4 ^ N.of_nat (S p0) <=? T0)%N &&
   (SzN (p0 - (M - 1)) (M - 1) <=? 4 ^ N.of_nat (M - 1) * (T0 + bD b))%N &&
   forallb (fun k => winAnyD (P + k) (P + k) Dlo (Z.to_N (UzC T0' p0 k))) (seq 0 (Nat.min M J)) &&
   (if Nat.leb M J then true else
      winAnyD P (P + M) Dlo 0 && forallb (fun p => winAnyD P (P + M) Dlo (Z.to_N (vwin p J)))
                                    (seq (p0 - M + 1) (S (Nat.min (p0 - J) J) - (p0 - M + 1)))))%bool.
Lemma trainChkND_eq P T0 D b p0 M : trainChkND P T0 D b p0 M = trainChkN P T0 D b p0 M.
Proof.
  unfold trainChkND, trainChkN. cbv zeta.
  rewrite (forallb_ext' (fun k => winAnyD (P + k) (P + k) (D + 2 - bD b) (Z.to_N (UzC (Z.of_N (T0 + bD b)) p0 k)))
                        (fun k => winAny (P + k) (P + k) (D + 2 - bD b) (Z.to_N (UzC (Z.of_N (T0 + bD b)) p0 k))))
    by (intro k; apply winAnyD_eq).
  rewrite winAnyD_eq.
  rewrite (forallb_ext' (fun p => winAnyD P (P + M) (D + 2 - bD b) (Z.to_N (vwin p (Jw P M))))
                        (fun p => winAny P (P + M) (D + 2 - bD b) (Z.to_N (vwin p (Jw P M)))))
    by (intro k; apply winAnyD_eq).
  exact eq_refl.
Qed.
Definition trainStepW (F : fam) (f : fstate) (p0 k : nat) : option (N * fam * N * fstate) :=
  let '(LP, xm, rho, Dv, b) := f in
  if (isChainFam F && trainChkND (fsP F) (3 * rho - Dv) Dv b p0 k)%bool then
    let '(rho', Dv') := regStateF (fsP F) rho Dv b p0 k in
    let F' := famSn k F in
    let LP' := lin3e0_fastphi.LpF (fsP F + k) in
    Some (gS2C p0 k + Dv - Dv' - bD b, F', vOf F' xm LP' rho', (LP', xm, rho', Dv', pDp))%N
  else None.
Lemma trainStepW_eq F f p0 k : trainStepW F f p0 k = trainStep F f p0 k.
Proof. destruct f as [[[[LP xm] rho] Dv] b]. unfold trainStepW, trainStep. rewrite trainChkND_eq. exact eq_refl. Qed.
Definition genStepX (Fm : fam) (s : N) (f : option fstate) (n : N) (R : list run) (Z : list titem) : option sst :=
  if len4 R then
    match lin3c4_cdiv.chOD Fm f R with
    | Some (inc, F2, s2, f2, R2) => Some (F2, s2, Some f2, (n + inc)%N, R2, Z, 1%nat)
    | None =>
      match f with
      | Some _ => None
      | None =>
        if cstepG R then
          match lin3s9_chain.cstepStep3G lin3s5_chain.fuH lin3s5_chain.fuR Fm s R with
          | Some (inc, _, F2, s2, R2) => Some (F2, s2, anaC F2 s2, (n + inc)%N, R2, Z, 1%nat)
          | None => None
          end
        else None
      end
    end
  else
    match unfold1 Z with
    | Some (rs, Z1) => Some (Fm, s, f, n, R ++ rs, Z1, 0%nat)
    | None => None
    end.
Lemma genStepX_imp Fm s f n R Z r : genStepX Fm s f n R Z = Some r -> genStep Fm s f n R Z = Some r.
Proof.
  unfold genStepX, genStep. destruct (len4 R); [|exact (fun h => h)].
  rewrite lin3s10_core.chOC_eq, lin3c4_cdiv.chOD_eq.
  destruct (chO Fm f R) as [[[[[inc F2] s2] f2] R2]|]; [exact (fun h => h)|].
  destruct f as [f0|]; [discriminate|]. destruct (cstepG R); [|exact (fun h => h)].
  rewrite lin3s10_core.cstepStep3GC_eq.
  destruct (lin3s9_chain.cstepStep3G _ _ Fm s R) as [[[[[inc x] F2] s2] R2]|]; [|exact (fun h => h)].
  rewrite lin3s10_core.anaCC_eq. exact (fun h => h).
Qed.
Definition sstepX (Fm : fam) (s : N) (f : option fstate) (n : N) (R : list run) (Z : list titem) : option sst :=
  match Z, R with
  | TReg p0 M :: Z', [] =>
    match f with
    | Some f0 =>
      let k := Nat.min (M - 1) (p0 - 1) in
      match (if Nat.leb 1 k then trainStepW Fm f0 p0 k else None) with
      | Some (inc, F2, s2, f2) => Some (F2, s2, Some f2, (n + inc)%N, [], TReg (p0 - k) (M - k) :: Z', 1%nat)
      | None =>
        match unfold1 Z with
        | Some (rs, Z1) => match unfold1 Z1 with Some (rs2, Z2) => Some (Fm, s, f, n, rs ++ rs2, Z2, 0%nat) | None => None end
        | None => None
        end
      end
    | None => None
    end
  | TReg p0 M :: Z', [(S0, G); (S1, six)] =>
    if ((six =? 6)%N && (G =? 6 * lin3e0_fastphi.LpF (S p0))%N)%bool
    then Some (Fm, s, f, n, [], TReg (S p0) (S M) :: Z', 0%nat)
    else genStepX Fm s f n R Z
  | _, _ => genStepX Fm s f n R Z
  end.
Lemma sstepX_imp Fm s f n R Z r : sstepX Fm s f n R Z = Some r -> sstep Fm s f n R Z = Some r.
Proof.
  unfold sstepX, sstep. destruct Z as [|[rz|p0 M] Z']; try apply genStepX_imp.
  destruct R as [|[[] G] [|[[] six] [|r3 R3]]]; try apply genStepX_imp.
  - destruct f as [f0|]; [|exact (fun h => h)]. cbv zeta. rewrite trainStepW_eq. exact (fun h => h).
  - destruct (_ && _)%bool; [exact (fun h => h)|apply genStepX_imp].
Qed.
Fixpoint chainLoopSX (fuel : nat) (Fm : fam) (s : N) (f : option fstate) (n : N) (R : list run) (Z : list titem)
  (st : nat) : fam * N * N * list run * list titem * nat :=
  match fuel with
  | O => (Fm, s, n, R, Z, st)
  | S fl =>
    match Z with
    | [] => (Fm, s, n, R, [], st)
    | _ =>
      match sstepX Fm s f n R Z with
      | Some (F2, s2, f2, n2, R2, Z2, d) => chainLoopSX fl F2 s2 f2 n2 R2 Z2 (d + st)
      | None => (Fm, s, n, R, Z, st)
      end
    end
  end.
Theorem chainLoopSX_sound fuel : forall Fm s f n R Z st F' s' n' R' Z' st' l0, SInv Fm s f ->
  chainLoopSX fuel Fm s f n R Z st = (F', s', n', R', Z', st') ->
  runR l0 Fm s n R Z -[tm]->* runR l0 F' s' n' R' Z'.
Proof.
  induction fuel as [|fl IH]; intros Fm s f n R Z st F' s' n' R' Z' st' l0 HI H; cbn [chainLoopSX] in H.
  - injection H as <- <- <- <- <- _. apply evstep_refl.
  - destruct Z as [|z Z0].
    + injection H as <- <- <- <- <- _. apply evstep_refl.
    + destruct (sstepX Fm s f n R (z :: Z0)) as [[[[[[[F2 s2] f2] n2] R2] Z2] d]|] eqn:E.
      * destruct (sstep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HI (sstepX_imp _ _ _ _ _ _ _ E)) as [HI2 R1].
        eapply evstep_trans; [exact R1|]. exact (IH _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HI2 H).
      * injection H as <- <- <- <- <- _. apply evstep_refl.
Qed.
Definition chainSvX (v : lmv) : smac := fun sc =>
  let '(c, Z) := sc in
    if (rshortF 64 (vR v) && tail_eqb (vT v) tE)%bool then
    match vdec v with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
        match chainLoopSX lin3s5_chain.fuK Fm sm (anaC Fm sm) (vn v) (vR v) Z 0 with
        | (F', s', n', R', Z', O) => None
        | (F', s', n', R', Z', S _) =>
          let PS := phiFNH F' s' in Some ((lm_out (vL0 v) n' (enc (fst PS)) (snd PS) R', Z'), 0%N)
        end
      else None
    | None => None
    end
    else None.
Definition try_chainX (sc : scfg) : option (scfg * N) :=
  match mklmvS (fst sc) with Some v => chainSvX v sc | None => None end.
Theorem try_chainX_sound : SMSound try_chainX.
Proof.
  intros [c Z] [c' Z'] k. unfold try_chainX. cbn [fst].
  destruct (mklmvS c) as [v|] eqn:Ev; [|discriminate]. cbn [chainSvX].
  destruct (rshortF 64 (vR v) && tail_eqb (vT v) tE)%bool eqn:Eg; [|discriminate].
  destruct (vdec v) as [[Fm sm]|] eqn:Ed; [|discriminate].
  destruct (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool eqn:Eb;
    [|discriminate].
  destruct (chainLoopSX lin3s5_chain.fuK Fm sm (anaC Fm sm) (vn v) (vR v) Z 0)
    as [[[[[F' s'] n'] R'] Z1] [|st]] eqn:EL; [discriminate|].
  intro H. injection H as <- <- <-.
  destruct (mklmvS_spec _ _ Ev) as [Hm HX].
  destruct (mklmv_den _ _ (HX (matI Z))) as [Hd _].
  destruct (mklmv_inv _ _ Hm) as (LL & RR & n & L0 & Dg & T & R0 & Ec & _ & _ & _ & Evv).
  assert (Hphi : vphi v = phiOpt (Some (Fm, sm))) by (rewrite Evv in Ed |- *; cbn in Ed |- *; rewrite Ed; reflexivity).
  rewrite Hphi, phiv_eq, lin3e1b_fastphi2.phiFNW2_eq in Eb.
  apply andb_prop in Eb as [Eb E4]. apply andb_prop in Eb as [Eb E3]. apply andb_prop in Eb as [HF Hs].
  apply famOKb_sound in HF. apply N.leb_le in Hs. rewrite lin3e0_fastphi.maxSNW_eq in Hs.
  apply list_nat_eqb_eq in E3. apply tail_eqb_eq in E4.
  assert (HXv : vX v = enc (vDg v)) by (rewrite Evv; reflexivity).
  pose proof (chainLoopSX_sound _ Fm sm _ (vn v) (vR v) Z 0 F' s' n' R' Z1 (S st) (den (vL0 v) 0inf)
                (conj HF (conj Hs (anaC_ok Fm sm))) EL) as Hr.
  unfold runR in Hr. rewrite <- E3, <- E4, <- HXv in Hr.
  apply multistep_evstep_iff in Hr. destruct Hr as [t Ht].
  exists t. split; [lia|].
  cbn [sden]. rewrite Hd, lm_out_app, lm_out_den, phiFNH_eq, lin3e1b_fastphi2.phiFNW2_eq. exact Ht.
Qed.
