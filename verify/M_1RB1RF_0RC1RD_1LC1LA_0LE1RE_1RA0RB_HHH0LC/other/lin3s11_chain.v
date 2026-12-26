From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3m3_chain lin3s10_core lin3s10_phi lin3s4_guard lin3s5_chain lin3s9_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s7_child lin3s8_bor lin3s8_chain lin3r13_train lin3s10_lm lin3s11_tape lin3s11_frame lin3s11_train.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition len4 (R : list run) : bool := match R with _ :: _ :: _ :: _ :: _ => true | _ => false end.
Lemma chF_app P f R inc f2 R2 X : len4 R = true -> chF P f R = Some (inc, f2, R2) -> chF P f (R ++ X) = Some (inc, f2, R2 ++ X).
Proof.
  destruct f as [[[[LP xm] rho] Dv] b]. unfold chF.
  destruct R as [|[[] G] [|[[] m] [|[[] h] [|r R']]]]; cbn [len4]; try discriminate.
  intros _. cbn [app]. destruct ((m =? 6)%N && (8 <? h)%N)%bool; [|discriminate].
  destruct (fastStep8 P rho Dv b G) as [[[k1 rho2] D2]|]; [|discriminate].
  intro H. injection H as <- <- <-. f_equal. f_equal. rewrite <- (pushn_app _ _ (r :: R') X) by congruence. reflexivity.
Qed.
Lemma chO_app F f R inc F2 s2 f2 R2 X : len4 R = true -> chO F f R = Some (inc, F2, s2, f2, R2) ->
  chO F f (R ++ X) = Some (inc, F2, s2, f2, R2 ++ X).
Proof.
  intro HL. destruct F as [P []|P []|P|P]; destruct f as [f0|]; cbn [chO]; try discriminate.
  - destruct (chF P f0 R) as [[[i3 f3] R3]|] eqn:E; [|discriminate].
    rewrite (chF_app _ _ _ _ _ _ X HL E). destruct f3 as [[[[a b] c] d] e]. intro H. injection H as <- <- <- <- <-. reflexivity.
  - destruct (chF P f0 R) as [[[i3 f3] R3]|] eqn:E; [|discriminate].
    rewrite (chF_app _ _ _ _ _ _ X HL E). destruct f3 as [[[[a b] c] d] e]. intro H. injection H as <- <- <- <- <-. reflexivity.
Qed.
Lemma wtake_app R : forall acc w h R' X, lin3m3_chain.wtake R acc = Some (w, h, R') ->
  lin3m3_chain.wtake (R ++ X) acc = Some (w, h, R' ++ X).
Proof.
  induction R as [|[[] h0] R IH]; intros acc w h R' X H; cbn [lin3m3_chain.wtake app] in H |- *; [discriminate| |].
  - destruct (8 <? h0)%N; [injection H as <- <- <-; reflexivity|].
    destruct (h0 =? 0)%N; [discriminate|]. apply IH, H.
  - destruct (64 <? h0)%N; [discriminate|]. destruct (h0 =? 0)%N; [discriminate|]. apply IH, H.
Qed.
Definition mapR (X : list run) (r : N * nat * fam * N * list run) : N * nat * fam * N * list run :=
  let '(a, b, c, d, R2) := r in (a, b, c, d, R2 ++ X).
Lemma cstepChkK3_app fc k F s G R1 X w h R' r : lin3m3_chain.wtake R1 [] = Some (w, h, R') -> R' <> [] ->
  lin3s5_chain.cstepChkK3 fc k F s ((S0, G) :: R1) = Some r ->
  lin3s5_chain.cstepChkK3 fc k F s ((S0, G) :: R1 ++ X) = Some (mapR X r).
Proof.
  intros Hw HR. cbn [lin3s5_chain.cstepChkK3]. rewrite (wtake_app _ _ _ _ _ X Hw), Hw.
  destruct (_ && _ && _)%bool; [|discriminate].
  repeat match goal with |- match ?x with _ => _ end = Some _ -> _ => destruct x; try discriminate end.
  intro H. injection H as <-. cbn [mapR]. rewrite pushn_app by exact HR. reflexivity.
Qed.
Definition cstepG (R : list run) : bool :=
  match R with
  | (S0, _) :: R1 => (rshortF 64 R1 && match lin3m3_chain.wtake R1 [] with Some (_, _, _ :: _) => true | _ => false end)%bool
  | _ => false
  end.
Lemma cstepStep3G_app fu fc F s R X r : cstepG R = true -> lin3s9_chain.cstepStep3G fu fc F s R = Some r ->
  lin3s9_chain.cstepStep3G fu fc F s (R ++ X) = Some (mapR X r).
Proof.
  destruct R as [|[[] G] R1]; cbn [cstepG]; try discriminate.
  destruct (rshortF 64 R1) eqn:Hs; [|discriminate].
  destruct (lin3m3_chain.wtake R1 []) as [[[w h] [|r1 R']]|] eqn:Hw; try discriminate. intros _.
  unfold lin3s9_chain.cstepStep3G. cbn [app].
  rewrite (rshortF_app _ _ X Hs).
  destruct (lin3s4_guard.rshort 64 R1); [|discriminate].
  unfold lin3s5_chain.cstepStep3. apply (cstepChkK3_app _ _ _ _ _ _ _ _ _ _ _ Hw). congruence.
Qed.
Definition sst : Type := (fam * N * option fstate * N * list run * list titem * nat)%type.
Definition genStep (F : fam) (s : N) (f : option fstate) (n : N) (R : list run) (Z : list titem) : option sst :=
  if len4 R then
    match lin3s10_core.chOC F f R with
    | Some (inc, F2, s2, f2, R2) => Some (F2, s2, Some f2, (n + inc)%N, R2, Z, 1%nat)
    | None =>
      if cstepG R then
        match lin3s10_core.cstepStep3GC lin3s5_chain.fuH lin3s5_chain.fuR F s R with
        | Some (inc, _, F2, s2, R2) => Some (F2, s2, lin3s10_core.anaCC F2 s2, (n + inc)%N, R2, Z, 1%nat)
        | None => None
        end
      else None
    end
  else
    match unfold1 Z with
    | Some (rs, Z1) => Some (F, s, f, n, R ++ rs, Z1, 0%nat)
    | None => None
    end.
Definition sstep (F : fam) (s : N) (f : option fstate) (n : N) (R : list run) (Z : list titem) : option sst :=
  match Z, R with
  | TReg p0 M :: Z', [] =>
    match f with
    | Some f0 =>
      let k := Nat.min (M - 1) (p0 - 1) in
      match (if Nat.leb 1 k then trainStep F f0 p0 k else None) with
      | Some (inc, F2, s2, f2) => Some (F2, s2, Some f2, (n + inc)%N, [], TReg (p0 - k) (M - k) :: Z', 1%nat)
      | None =>
        match unfold1 Z with
        | Some (rs, Z1) => match unfold1 Z1 with Some (rs2, Z2) => Some (F, s, f, n, rs ++ rs2, Z2, 0%nat) | None => None end
        | None => None
        end
      end
    | None => None
    end
  | TReg p0 M :: Z', [(S0, G); (S1, six)] =>
    if ((six =? 6)%N && (G =? 6 * lin3e0_fastphi.LpF (S p0))%N)%bool
    then Some (F, s, f, n, [], TReg (S p0) (S M) :: Z', 0%nat)
    else genStep F s f n R Z
  | _, _ => genStep F s f n R Z
  end.
Definition SInv (F : fam) (s : N) (f : option fstate) : Prop := famOK F /\ (s <= maxSN F)%N /\ CInv F s f.
Definition runR (l0 : side) (F : fam) (s n : N) (R : list run) (Z : list titem) :=
  cfgR l0 (N.to_nat n) (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den (R ++ matI Z) 0inf).
Lemma genStep_sound F s f n R Z F2 s2 f2 n2 R2 Z2 d l0 : SInv F s f ->
  genStep F s f n R Z = Some (F2, s2, f2, n2, R2, Z2, d) ->
  SInv F2 s2 f2 /\ runR l0 F s n R Z -[tm]->* runR l0 F2 s2 n2 R2 Z2.
Proof.
  intros (HF & Hs & HC). unfold genStep. rewrite lin3s10_core.chOC_eq, lin3s10_core.cstepStep3GC_eq.
  destruct (len4 R) eqn:HL.
  - destruct (chO F f R) as [[[[[inc F3] s3] f3] R3]|] eqn:E.
    + intro H. injection H as <- <- <- <- <- <- _.
      destruct (chO_sound F s f (R ++ matI Z) inc F3 s3 f3 (R3 ++ matI Z) l0 (N.to_nat n) HC (chO_app _ _ _ _ _ _ _ _ _ HL E))
        as (HF3 & Hs3 & HC3 & Hr).
      split; [split; [exact HF3|split; [exact Hs3|exact HC3]]|].
      unfold runR. replace (N.to_nat (n + inc)) with (N.to_nat inc + N.to_nat n)%nat by lia. exact Hr.
    + destruct (cstepG R) eqn:HG; [|discriminate].
      destruct (lin3s9_chain.cstepStep3G lin3s5_chain.fuH lin3s5_chain.fuR F s R) as [[[[[inc z] F3] s3] R3]|] eqn:E2;
        [|discriminate].
      intro H. injection H as <- <- <- <- <- <- _.
      pose proof (cstepStep3G_app _ _ _ _ _ (matI Z) _ HG E2) as E3. cbn [mapR] in E3.
      destruct (lin3s9_chain.cstepStep3G_sound _ _ F s (R ++ matI Z) inc z F3 s3 (R3 ++ matI Z) l0 (N.to_nat n) HF Hs E3)
        as (HF3 & Hs3 & Hr).
      split; [split; [exact HF3|split; [exact Hs3|]]|].
      * rewrite lin3s10_core.anaCC_eq. apply anaC_ok.
      * unfold runR. replace (N.to_nat (n + inc)) with (N.to_nat inc + N.to_nat n)%nat by lia. exact Hr.
  - destruct (unfold1 Z) as [[rs Z1]|] eqn:E; [|discriminate].
    intro H. injection H as <- <- <- <- <- <- _.
    split; [split; [exact HF|split; [exact Hs|exact HC]]|].
    unfold runR. rewrite (unfold1_spec _ _ _ E), app_assoc. apply evstep_refl.
Qed.
Theorem sstep_sound F s f n R Z F2 s2 f2 n2 R2 Z2 d l0 : SInv F s f ->
  sstep F s f n R Z = Some (F2, s2, f2, n2, R2, Z2, d) ->
  SInv F2 s2 f2 /\ runR l0 F s n R Z -[tm]->* runR l0 F2 s2 n2 R2 Z2.
Proof.
  intros HI. pose proof HI as (HF & Hs & HC). unfold sstep.
  destruct Z as [|[r|p0 M] Z']; [apply genStep_sound; exact HI|apply genStep_sound; exact HI|].
  destruct R as [|[[] G] [|[[] six] [|r3 R3]]]; try (apply genStep_sound; exact HI).
  -
    destruct f as [f0|]; [|discriminate].
    destruct (Nat.leb 1 (Nat.min (M - 1) (p0 - 1))) eqn:Ek.
    + destruct (trainStep F f0 p0 (Nat.min (M - 1) (p0 - 1))) as [[[[inc F3] s3] f3]|] eqn:Et.
      * intro H. injection H as <- <- <- <- <- <- _.
        apply Nat.leb_le in Ek. set (k := Nat.min (M - 1) (p0 - 1)) in *.
        destruct (trainStep_items p0 M k Z' ltac:(lia) ltac:(lia) ltac:(lia)) as (Hh & E1 & E2).
        destruct (trainStep_chRun F s f0 p0 k _ ((S1, 6%N) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z')
                    inc F3 s3 f3 HC Et Hh) as [_ Hr].
        destruct (chRun_sound k F s f0 _ inc F3 s3 f3 _ _ l0 (N.to_nat n) HC Hr) as (HF3 & Hs3 & HC3 & R1).
        split; [split; [exact HF3|split; [exact Hs3|exact HC3]]|].
        unfold runR. cbn [app]. rewrite E1, <- E2.
        replace (N.to_nat (n + inc)) with (N.to_nat inc + N.to_nat n)%nat by lia. exact R1.
      * destruct (unfold1 (TReg p0 M :: Z')) as [[rs Z1]|] eqn:E1; [|discriminate].
        destruct (unfold1 Z1) as [[rs2 Z2']|] eqn:E2; [|discriminate].
        intro H. injection H as <- <- <- <- <- <- _.
        split; [exact HI|]. unfold runR. cbn [app].
        rewrite (unfold1_spec _ _ _ E1), (unfold1_spec _ _ _ E2), app_assoc. apply evstep_refl.
    + destruct (unfold1 (TReg p0 M :: Z')) as [[rs Z1]|] eqn:E1; [|discriminate].
      destruct (unfold1 Z1) as [[rs2 Z2']|] eqn:E2; [|discriminate].
      intro H. injection H as <- <- <- <- <- <- _.
      split; [exact HI|]. unfold runR. cbn [app].
      rewrite (unfold1_spec _ _ _ E1), (unfold1_spec _ _ _ E2), app_assoc. apply evstep_refl.
  -
    destruct ((six =? 6)%N && (G =? 6 * lin3e0_fastphi.LpF (S p0))%N)%bool eqn:Eb; [|apply genStep_sound; exact HI].
    apply andb_prop in Eb as [E6 EG]. apply N.eqb_eq in E6. apply N.eqb_eq in EG.
    rewrite lin3e0_fastphi.LpF_eq in EG. subst six G.
    intro H. injection H as <- <- <- <- <- <- _.
    split; [exact HI|]. unfold runR. cbn [app]. rewrite <- fold1_spec. apply evstep_refl.
Qed.
Fixpoint chainLoopS (fu fc fuel : nat) (F : fam) (s : N) (f : option fstate) (n : N) (R : list run) (Z : list titem)
  (st : nat) : fam * N * N * list run * list titem * nat :=
  match fuel with
  | O => (F, s, n, R, Z, st)
  | S fl =>
    match Z with
    | [] => let '(F', s', n', R', st') := lin3s10_core.chainLoop9C fu fc fl F s f n R st in (F', s', n', R', [], st')
    | _ =>
      match sstep F s f n R Z with
      | Some (F2, s2, f2, n2, R2, Z2, d) => chainLoopS fu fc fl F2 s2 f2 n2 R2 Z2 (d + st)
      | None => (F, s, n, R, Z, st)
      end
    end
  end.
Theorem chainLoopS_sound fu fc fuel : forall F s f n R Z st F' s' n' R' Z' st' l0, SInv F s f ->
  chainLoopS fu fc fuel F s f n R Z st = (F', s', n', R', Z', st') ->
  runR l0 F s n R Z -[tm]->* runR l0 F' s' n' R' Z'.
Proof.
  induction fuel as [|fl IH]; intros F s f n R Z st F' s' n' R' Z' st' l0 HI H; cbn [chainLoopS] in H.
  - injection H as <- <- <- <- <- _. apply evstep_refl.
  - destruct Z as [|z Z0].
    + rewrite lin3s10_core.chainLoop9C_eq in H.
      destruct (lin3s9_chain.chainLoop9 fu fc fl F s f n R st) as [[[[F1 s1] n1] R1] st1] eqn:EL.
      injection H as <- <- <- <- <- _. destruct HI as (HF & Hs & HC).
      unfold runR. cbn [matI]. rewrite !app_nil_r.
      exact (lin3s9_chain.chainLoop9_sound fu fc fl F s f n R st F1 s1 n1 R1 st1 l0 HF Hs HC EL).
    + destruct (sstep F s f n R (z :: Z0)) as [[[[[[[F2 s2] f2] n2] R2] Z2] d]|] eqn:E.
      * destruct (sstep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HI E) as [HI2 R1].
        eapply evstep_trans; [exact R1|]. exact (IH _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HI2 H).
      * injection H as <- <- <- <- <- _. apply evstep_refl.
Qed.
Definition try_chainS (sc : scfg) : option (scfg * N) :=
  let '(c, Z) := sc in
  match mklmvS c with
  | Some v =>
    if (rshortF 64 (vR v) && tail_eqb (vT v) tE)%bool then
    match vdec v with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
        match chainLoopS lin3s5_chain.fuH lin3s5_chain.fuR lin3s5_chain.fuK Fm sm (lin3s10_core.anaCC Fm sm) (vn v) (vR v) Z 0 with
        | (F', s', n', R', Z', O) => None
        | (F', s', n', R', Z', S _) =>
          let PS := lin3s10_phi.phiFNC F' s' in Some ((lm_out (vL0 v) n' (enc (fst PS)) (snd PS) R', Z'), 0%N)
        end
      else None
    | None => None
    end
    else None
  | None => None
  end.
Theorem try_chainS_sound : SMSound try_chainS.
Proof.
  intros [c Z] [c' Z'] k. cbn [try_chainS].
  destruct (mklmvS c) as [v|] eqn:Ev; [|discriminate].
  destruct (rshortF 64 (vR v) && tail_eqb (vT v) tE)%bool eqn:Eg; [|discriminate].
  destruct (vdec v) as [[Fm sm]|] eqn:Ed; [|discriminate].
  destruct (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool eqn:Eb;
    [|discriminate].
  destruct (chainLoopS lin3s5_chain.fuH lin3s5_chain.fuR lin3s5_chain.fuK Fm sm (lin3s10_core.anaCC Fm sm) (vn v) (vR v) Z 0)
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
  pose proof (chainLoopS_sound _ _ _ Fm sm _ (vn v) (vR v) Z 0 F' s' n' R' Z1 (S st) (den (vL0 v) 0inf)
                (conj HF (conj Hs (eq_ind _ (fun x => CInv Fm sm x) (anaC_ok Fm sm) _ (eq_sym (lin3s10_core.anaCC_eq Fm sm))))) EL)
    as Hr.
  unfold runR in Hr. rewrite <- E3, <- E4, <- HXv in Hr.
  apply multistep_evstep_iff in Hr. destruct Hr as [t Ht].
  exists t. split; [lia|].
  cbn [sden]. rewrite Hd, lm_out_app, lm_out_den, lin3s10_phi.phiFNC_eq, lin3e1b_fastphi2.phiFNW2_eq. exact Ht.
Qed.
