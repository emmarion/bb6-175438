From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c3_marker lin3e0_fastphi lin3e1b_fastphi2 lin3s10_abs lin3s10_phi lin3s5_absorb.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s7_child lin3s8_absorb lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s10_lm lin3s10_core lin3s11_tape lin3s11_frame lin3s11_train lin3s11_chain lin3s11_abs.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition trainStepA (F : fam) (a : fstate) (p0 k : nat) : option (N * fam * N * fstate) :=
  let '(LP, xm, rho, Dv, b) := a in
  if (isAbsFam F && Nat.leb 2 (fsP F) && isDp b && trainChkN (fsP F) (3 * rho - Dv) Dv pDp (S p0) (S k))%bool then
    let '(rho', Dv') := regStateF (fsP F) rho Dv pDp (S p0) (S k) in
    let F' := famSn (S k) F in
    let LP' := lin3e0_fastphi.LpF (fsP F + S k) in
    Some ((gS2C (S p0) (S k) + Dv - Dv' - bD pDp)%N, F', (vOf F' xm LP' rho' - 1)%N, (LP', xm, rho', Dv', pDp))
  else None.
Lemma isDp_eq b : isDp b = true -> b = pDp.
Proof. destruct b; cbn; congruence. Qed.
Theorem trainStepA_abRun F s a p0 k h R'' inc F' s' a' : AInv F s a ->
  trainStepA F a p0 k = Some (inc, F', s', a') -> (4 <= h)%N ->
  (k <= p0)%nat /\
  abRun F s a (regRunsA (S p0) (S k) ++ (S0, h) :: R'') (S k) = Some (inc, F', s', a', pushn S0 (h - 4) R'', regGaps (S p0) (S k)).
Proof.
  destruct a as [[[[LP xm] rho] Dv] bb]. intros HA H Hh. unfold trainStepA in H.
  destruct (isAbsFam F && Nat.leb 2 (fsP F) && isDp bb && trainChkN (fsP F) (3 * rho - Dv) Dv pDp (S p0) (S k))%bool eqn:Ec;
    [|discriminate].
  apply andb_prop in Ec as [Ec Ek]. apply andb_prop in Ec as [Ec Eb]. apply andb_prop in Ec as [HF HP].
  apply Nat.leb_le in HP. apply isDp_eq in Eb. subst bb. rewrite trainChkN_eq in Ek.
  destruct HA as (P & HPT & _ & HL & _ & _ & HI).
  assert (EP : fsP F = P) by (destruct (famPT_spec _ _ HPT) as [->| ->]; reflexivity).
  rewrite EP in *.
  destruct (trainChk_sound _ _ _ _ _ _ HI Ek) as (Hm & kk & rho' & Dv' & Hr).
  destruct (regState_ok P rho Dv pDp (S p0) (S k) kk rho' Dv' HI ltac:(lia) ltac:(lia) Hr) as [ES Ekk].
  rewrite regStateF_eq, ES in H. injection H as <- <- <- <-.
  split; [lia|].
  assert (HF' : isAbsFam F = true) by exact HF.
  rewrite (abRun_reg (S k) (S p0) F s _ _ LP xm rho Dv h R'' kk rho' Dv' eq_refl eq_refl HF'
             ltac:(rewrite EP; lia) ltac:(lia) ltac:(rewrite EP; exact Hr) Hh).
  rewrite HL, iter4_LpN, lin3e0_fastphi.LpF_eq. cbn [bD] in Ekk. rewrite <- Ekk. reflexivity.
Qed.
Theorem trainStepA_items p0 M k Z : (k < M)%nat -> (k <= p0)%nat ->
  (4 <= 6 * LpN (p0 - k))%N /\
  (S0, (6 * LpN (S p0) - 4)%N) :: (S1, 6%N) :: matI (TReg p0 M :: Z) =
    regRunsA (S p0) (S k) ++ (S0, (6 * LpN (p0 - k))%N) :: ((S1, 6%N) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z) /\
  pushn S0 (6 * LpN (p0 - k) - 4) ((S1, 6%N) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z) =
    [(S0, (6 * LpN (p0 - k) - 4)%N); (S1, 6%N)] ++ matI (TReg (Nat.pred (p0 - k)) (M - k - 1) :: Z).
Proof.
  intros H1 H2. pose proof (LpN_pos' (p0 - k)) as Hl. split; [lia|]. split.
  - cbn [matI]. replace M with (k + (S (M - k - 1)))%nat at 1 by lia.
    rewrite regRuns_add, <- app_assoc, regRuns_C. cbn [regRunsA app regRuns].
    replace (Nat.pred (S p0)) with p0 by reflexivity. reflexivity.
  - unfold pushn. destruct (6 * LpN (p0 - k) - 4)%N eqn:E6; [lia|]. reflexivity.
Qed.
Lemma absFC_app F a R inc F2 s2 a2 R2 X : len4 R = true -> absFC F a R = Some (inc, F2, s2, a2, R2) ->
  absFC F a (R ++ X) = Some (inc, F2, s2, a2, R2 ++ X).
Proof.
  destruct a as [[[[LP xm] rho] Dv] b]. unfold absFC.
  destruct (lin3s8_absorb.famPT F) as [P|]; [|discriminate].
  destruct R as [|[[] G] [|[[] m] [|[[] h] [|r R']]]]; cbn [len4]; try discriminate.
  intros _. cbn [app]. destruct (_ && _)%bool; [|discriminate].
  destruct (lin3s10_abs.fastStep8L P rho Dv pDp (G + 4)) as [[[k1 rho2] D2]|]; [|discriminate].
  intro H. injection H as <- <- <- <- <-. rewrite <- (pushn_app _ _ (r :: R') X) by congruence. reflexivity.
Qed.
Lemma absOC_app F a R inc F2 s2 a2 R2 X : len4 R = true -> absOC F a R = Some (inc, F2, s2, a2, R2) ->
  absOC F a (R ++ X) = Some (inc, F2, s2, a2, R2 ++ X).
Proof. destruct a as [a0|]; [apply absFC_app|discriminate]. Qed.
Lemma absorbStep3C_app fu F s PS dh R r X : len4 R = true -> absorbStep3C fu F s PS dh R = Some r ->
  absorbStep3C fu F s PS dh (R ++ X) =
    Some (let '(a1, a2, a3, a4, a5, R2) := r in (a1, a2, a3, a4, a5, R2 ++ X)).
Proof.
  unfold absorbStep3C. destruct R as [|[[] G] [|[[] m] [|[[] h] [|r1 R']]]]; cbn [len4]; try discriminate.
  intros _. cbn [app]. destruct (N.eqb m 6); [|discriminate].
  destruct (jumpF3C fu F s G PS dh) as [k PSk]. cbv zeta.
  destruct (_ && _ && _)%bool; [|discriminate].
  destruct (lin3c3_marker.mcontact _ _ _) as [[[Y T'] c]|]; [|discriminate].
  destruct (N.leb (N.of_nat c) h); [|discriminate].
  destruct (canonPC F (s - k) (snd dh) Y T') as [[[[F2 s2] PS2] cr']|]; [|discriminate].
  intro H. injection H as <-. cbv beta iota. rewrite <- (pushn_app _ _ (r1 :: R') X) by congruence. reflexivity.
Qed.
Definition sstA : Type := (fam * N * option fstate * N * list run * list titem * nat)%type.
Definition genStepA (fu : nat) (F : fam) (s : N) (a : option fstate) (n : N) (R : list run) (Z : list titem) : option sstA :=
  if len4 R then
    match absOC F a R with
    | Some (inc, F2, s2, a2, R2) => Some (F2, s2, Some a2, (n + inc)%N, R2, Z, 1%nat)
    | None =>
      match absorbStep3C fu F s (lin3s10_phi.phiFNC F s) ((-2)%Z, 0%Z) R with
      | Some (inc, F2, s2, _, _, R2) => Some (F2, s2, anaAC F2 s2, (n + inc)%N, R2, Z, 1%nat)
      | None => None
      end
    end
  else
    match unfold1 Z with
    | Some (rs, Z1) => Some (F, s, a, n, R ++ rs, Z1, 0%nat)
    | None => None
    end.
Definition sstepA (fu : nat) (F : fam) (s : N) (a : option fstate) (n : N) (R : list run) (Z : list titem) : option sstA :=
  match Z, R, a with
  | TReg p0 M :: Z', [(S0, G); (S1, six)], Some a0 =>
    if ((six =? 6)%N && (G + 4 =? 6 * lin3e0_fastphi.LpF (S p0))%N && Nat.leb 1 M)%bool then
      let k := Nat.min (M - 1) p0 in
      match trainStepA F a0 p0 k with
      | Some (inc, F2, s2, a2) =>
        Some (F2, s2, Some a2, (n + inc)%N, [(S0, (6 * LpN (p0 - k) - 4)%N); (S1, 6%N)],
              TReg (Nat.pred (p0 - k)) (M - k - 1) :: Z', 1%nat)
      | None => genStepA fu F s a n R Z
      end
    else genStepA fu F s a n R Z
  | _, _, _ => genStepA fu F s a n R Z
  end.
Definition SInvA (F : fam) (s : N) (a : option fstate) : Prop := famOK F /\ (s <= maxSN F)%N /\ AInvO F s a.
Lemma genStepA_sound fu F s a n R Z F2 s2 a2 n2 R2 Z2 d l0 : SInvA F s a ->
  genStepA fu F s a n R Z = Some (F2, s2, a2, n2, R2, Z2, d) ->
  SInvA F2 s2 a2 /\ runR l0 F s n R Z -[tm]->* runR l0 F2 s2 n2 R2 Z2.
Proof.
  intros (HF & Hs & HA). unfold genStepA.
  destruct (len4 R) eqn:HL.
  - destruct (absOC F a R) as [[[[[inc F3] s3] a3] R3]|] eqn:E.
    + intro H. injection H as <- <- <- <- <- <- _.
      pose proof (absOC_app _ _ _ _ _ _ _ _ (matI Z) HL E) as E'. rewrite absOC_eq in E'.
      destruct a as [a0|]; [|discriminate]. cbn [absO] in E'.
      destruct (absF_sound F s a0 (R ++ matI Z) inc F3 s3 a3 (R3 ++ matI Z) l0 (N.to_nat n) Hs HA E')
        as (HF3 & Hs3 & HA3 & Hr).
      split; [split; [exact HF3|split; [exact Hs3|exact HA3]]|].
      unfold runR. replace (N.to_nat (n + inc)) with (N.to_nat inc + N.to_nat n)%nat by lia. exact Hr.
    + destruct (absorbStep3C fu F s (lin3s10_phi.phiFNC F s) ((-2)%Z, 0%Z) R) as [[[[[[inc F3] s3] x] y] R3]|] eqn:E2;
        [|discriminate].
      intro H. injection H as <- <- <- <- <- <- _.
      pose proof (absorbStep3C_app _ _ _ _ _ _ _ (matI Z) HL E2) as E3. cbn in E3.
      rewrite absorbStep3C_eq in E3.
      destruct (lin3s5_absorb.absorbStep3_sound fu F s _ _ (R ++ matI Z) inc F3 s3 x y (R3 ++ matI Z) l0 (N.to_nat n)
                  HF Hs (lin3s10_phi.phiFNC_eq F s) E3) as (HF3 & Hs3 & _ & Hr).
      split; [split; [exact HF3|split; [exact Hs3|]]|].
      * rewrite anaAC_eq. apply anaA_ok.
      * unfold runR. replace (N.to_nat (n + inc)) with (N.to_nat inc + N.to_nat n)%nat by lia. exact Hr.
  - destruct (unfold1 Z) as [[rs Z1]|] eqn:E; [|discriminate].
    intro H. injection H as <- <- <- <- <- <- _.
    split; [split; [exact HF|split; [exact Hs|exact HA]]|].
    unfold runR. rewrite (unfold1_spec _ _ _ E), app_assoc. apply evstep_refl.
Qed.
Theorem sstepA_sound fu F s a n R Z F2 s2 a2 n2 R2 Z2 d l0 : SInvA F s a ->
  sstepA fu F s a n R Z = Some (F2, s2, a2, n2, R2, Z2, d) ->
  SInvA F2 s2 a2 /\ runR l0 F s n R Z -[tm]->* runR l0 F2 s2 n2 R2 Z2.
Proof.
  intros HI. pose proof HI as (HF & Hs & HA). unfold sstepA.
  destruct Z as [|[r|p0 M] Z']; [apply genStepA_sound; exact HI|apply genStepA_sound; exact HI|].
  destruct R as [|[[] G] [|[[] six] [|r3 R3]]]; try (apply genStepA_sound; exact HI).
  destruct a as [a0|]; [|apply genStepA_sound; exact HI].
  destruct ((six =? 6)%N && (G + 4 =? 6 * lin3e0_fastphi.LpF (S p0))%N && Nat.leb 1 M)%bool eqn:Eb;
    [|apply genStepA_sound; exact HI].
  destruct (trainStepA F a0 p0 (Nat.min (M - 1) p0)) as [[[[inc F3] s3] a3]|] eqn:Et; [|apply genStepA_sound; exact HI].
  intro H. injection H as <- <- <- <- <- <- _.
  apply andb_prop in Eb as [Eb E1]. apply andb_prop in Eb as [E6 EG].
  apply N.eqb_eq in E6. apply N.eqb_eq in EG. apply Nat.leb_le in E1. subst six.
  rewrite lin3e0_fastphi.LpF_eq in EG.
  set (k := Nat.min (M - 1) p0) in *.
  destruct (trainStepA_items p0 M k Z' ltac:(lia) ltac:(lia)) as (Hh & EI1 & EI2).
  destruct (trainStepA_abRun F s a0 p0 k _ ((S1, 6%N) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z')
              inc F3 s3 a3 HA Et Hh) as [_ Hr].
  destruct (abRun_sound (S k) F s a0 _ inc F3 s3 a3 _ _ l0 (N.to_nat n) HA Hr) as (HF3 & Hs3 & HA3 & R1).
  split; [split; [exact HF3|split; [exact Hs3|exact HA3]]|].
  assert (EQL : [(S0, G); (S1, 6%N)] ++ matI (TReg p0 M :: Z') = regRunsA (S p0) (S k) ++ (S0, (6 * LpN (p0 - k))%N) ::
                 ((S1, 6%N) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z')).
  { replace G with (6 * LpN (S p0) - 4)%N by lia. exact EI1. }
  unfold runR.
  match goal with |- cfgR ?l ?m ?e (?t *> den _ ?z) -[tm]->* ?B =>
    change (cfgR l m e (t *> den ([(S0, G); (S1, 6%N)] ++ matI (TReg p0 M :: Z')) z) -[tm]->* B) end.
  rewrite EQL.
  match goal with |- ?A -[tm]->* cfgR ?l ?m ?e (?t *> den _ ?z) =>
    change (A -[tm]->* cfgR l m e (t *> den ([(S0, (6 * LpN (p0 - k) - 4)%N); (S1, 6%N)] ++
              matI (TReg (Nat.pred (p0 - k)) (M - k - 1) :: Z')) z)) end.
  rewrite <- EI2.
  replace (N.to_nat (n + inc)) with (N.to_nat inc + N.to_nat n)%nat by lia. exact R1.
Qed.
Fixpoint absLoopS (fu fuel : nat) (F : fam) (s : N) (a : option fstate) (n : N) (R : list run) (Z : list titem)
  (st : nat) : fam * N * N * list run * list titem * nat :=
  match fuel with
  | O => (F, s, n, R, Z, st)
  | S fl =>
    match Z with
    | [] => let '(F', s', n', R', st') := absorbLoop8D fu fl F s a n R st in (F', s', n', R', [], st')
    | _ =>
      match sstepA fu F s a n R Z with
      | Some (F2, s2, a2, n2, R2, Z2, d) => absLoopS fu fl F2 s2 a2 n2 R2 Z2 (d + st)
      | None => (F, s, n, R, Z, st)
      end
    end
  end.
Theorem absLoopS_sound fu fuel : forall F s a n R Z st F' s' n' R' Z' st' l0, SInvA F s a ->
  absLoopS fu fuel F s a n R Z st = (F', s', n', R', Z', st') ->
  runR l0 F s n R Z -[tm]->* runR l0 F' s' n' R' Z'.
Proof.
  induction fuel as [|fl IH]; intros F s a n R Z st F' s' n' R' Z' st' l0 HI H; cbn [absLoopS] in H.
  - injection H as <- <- <- <- <- _. apply evstep_refl.
  - destruct Z as [|z Z0].
    + rewrite absorbLoop8D_eq, absorbLoop8C_eq in H.
      destruct (lin3s8_absorb.absorbLoop8 fu fl F s a n R st) as [[[[F1 s1] n1] R1] st1] eqn:EL.
      injection H as <- <- <- <- <- _. destruct HI as (HF & Hs & HA).
      unfold runR. cbn [matI]. rewrite !app_nil_r.
      exact (absorbLoop8_sound fu fl F s a n R st F1 s1 n1 R1 st1 l0 HF Hs HA EL).
    + destruct (sstepA fu F s a n R (z :: Z0)) as [[[[[[[F2 s2] a2] n2] R2] Z2] d]|] eqn:E.
      * destruct (sstepA_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HI E) as [HI2 R1].
        eapply evstep_trans; [exact R1|]. exact (IH _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HI2 H).
      * injection H as <- <- <- <- <- _. apply evstep_refl.
Qed.
Definition try_absorbS (sc : scfg) : option (scfg * N) :=
  let '(c, Z) := sc in
  match mklmvS c with
  | Some v =>
    match vdec v with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
        match absLoopS lin3s5_absorb.fuA lin3s5_absorb.fuL Fm sm (anaAC Fm sm) (vn v) (vR v) Z 0 with
        | (F', s', n', R', Z', O) => None
        | (F', s', n', R', Z', S _) =>
          let PS := lin3s10_phi.phiFNC F' s' in Some ((lm_out (vL0 v) n' (enc (fst PS)) (snd PS) R', Z'), 0%N)
        end
      else None
    | None => None
    end
  | None => None
  end.
Theorem try_absorbS_sound : SMSound try_absorbS.
Proof.
  intros [c Z] [c' Z'] k. cbn [try_absorbS].
  destruct (mklmvS c) as [v|] eqn:Ev; [|discriminate].
  destruct (vdec v) as [[Fm sm]|] eqn:Ed; [|discriminate].
  destruct (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool eqn:Eb;
    [|discriminate].
  destruct (absLoopS lin3s5_absorb.fuA lin3s5_absorb.fuL Fm sm (anaAC Fm sm) (vn v) (vR v) Z 0)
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
  pose proof (absLoopS_sound _ _ Fm sm _ (vn v) (vR v) Z 0 F' s' n' R' Z1 (S st) (den (vL0 v) 0inf)
                (conj HF (conj Hs (eq_ind _ (fun x => AInvO Fm sm x) (anaA_ok Fm sm) _ (eq_sym (anaAC_eq Fm sm))))) EL)
    as Hr.
  unfold runR in Hr. rewrite <- E3, <- E4, <- HXv in Hr.
  apply multistep_evstep_iff in Hr. destruct Hr as [t Ht].
  exists t. split; [lia|].
  cbn [sden]. rewrite Hd, lm_out_app, lm_out_den, lin3s10_phi.phiFNC_eq, lin3e1b_fastphi2.phiFNW2_eq. exact Ht.
Qed.
