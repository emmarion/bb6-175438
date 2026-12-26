From BusyCoq Require Helper TM.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3s5_absorb lin3s7_child lin3s8_absorb.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s10_phi lin3s10_core lin3s10_lm lin3s11_tape lin3s11_frame lin3s11_abs lin3s14_rmac1 lin3s14_ltape lin3s14_lmove.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Fixpoint fill (k : nat) (R : list run) (Z : list titem) : list run * list titem :=
  match k with
  | O => (R, Z)
  | S k' => if lenGe 4 R then (R, Z) else
            match unfold1 Z with Some (rs, Z') => fill k' (R ++ rs) Z' | None => (R, Z) end
  end.
Lemma fill_spec k : forall R Z R1 Z1, fill k R Z = (R1, Z1) -> R1 ++ matI Z1 = R ++ matI Z.
Proof.
  induction k as [|k IH]; intros R Z R1 Z1 H; cbn [fill] in H; [injection H as <- <-; reflexivity|].
  destruct (lenGe 4 R); [injection H as <- <-; reflexivity|].
  destruct (unfold1 Z) as [[rs Z']|] eqn:E; [|injection H as <- <-; reflexivity].
  rewrite (IH _ _ _ _ H), (unfold1_spec _ _ _ E), app_assoc. reflexivity.
Qed.
Definition isNilZ (Z : list titem) : bool := match Z with [] => true | _ => false end.
Fixpoint absLoopS (fu fuel : nat) (Fm : fam) (s : N) (a : option lin3s7_child.fstate) (n : N) (R : list run)
  (Z : list titem) (st : nat) : fam * N * N * list run * list titem * nat :=
  match fuel with
  | O => (Fm, s, n, R, Z, st)
  | S f =>
    let '(R1, Z1) := fill 8 R Z in
    if (lenGe 4 R1 || isNilZ Z1)%bool then
      match absOC Fm a R1 with
      | Some (inc, F2, s2, a2, R2) => absLoopS fu f F2 s2 (Some a2) (n + inc)%N R2 Z1 (S st)
      | None =>
        match absorbStep3C fu Fm s (phiFNC Fm s) ((-2)%Z, 0%Z) R1 with
        | Some (inc, F2, s2, _, _, R2) => absLoopS fu f F2 s2 (anaAC F2 s2) (n + inc)%N R2 Z1 (S st)
        | None => (Fm, s, n, R1, Z1, st)
        end
      end
    else (Fm, s, n, R1, Z1, st)
  end.
Lemma absOC_fill Fm a R1 Z1 : (lenGe 4 R1 || isNilZ Z1)%bool = true ->
  absOC Fm a (R1 ++ matI Z1) =
  match absOC Fm a R1 with Some (i, F2, s2, a2, R2) => Some (i, F2, s2, a2, R2 ++ matI Z1) | None => None end.
Proof.
  intro H. destruct (lenGe 4 R1) eqn:E.
  - apply absOC_app, E.
  - destruct Z1; [|discriminate]. cbn [matI]. rewrite app_nil_r.
    destruct (absOC Fm a R1) as [[[[[i F2] s2] a2] R2]|]; [rewrite app_nil_r|]; reflexivity.
Qed.
Lemma step3_fill fu F s PS dh R1 Z1 : (lenGe 4 R1 || isNilZ Z1)%bool = true ->
  absorbStep3C fu F s PS dh (R1 ++ matI Z1) =
  match absorbStep3C fu F s PS dh R1 with Some (i, F2, s2, P2, d2, R2) => Some (i, F2, s2, P2, d2, R2 ++ matI Z1)
  | None => None end.
Proof.
  intro H. destruct (lenGe 4 R1) eqn:E.
  - apply absorbStep3C_app, E.
  - destruct Z1; [|discriminate]. cbn [matI]. rewrite app_nil_r.
    destruct (absorbStep3C fu F s PS dh R1) as [[[[[[i F2] s2] P2] d2] R2]|]; [rewrite app_nil_r|]; reflexivity.
Qed.
Theorem absLoopS_sound fu fuel : forall F s a n R Z st F' s' n' R' Z' st' l0,
  famOK F -> (s <= maxSN F)%N -> lin3s8_absorb.AInvO F s a ->
  absLoopS fu fuel F s a n R Z st = (F', s', n', R', Z', st') ->
  cfgR l0 (N.to_nat n) (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den (R ++ matI Z) 0inf) -[tm]->*
  cfgR l0 (N.to_nat n') (enc (fst (phiFN F' s'))) (tc (snd (phiFN F' s')) *> den (R' ++ matI Z') 0inf).
Proof.
  induction fuel as [|f IH]; intros F s a n R Z st F' s' n' R' Z' st' l0 HF Hs Ha H; cbn [absLoopS] in H.
  - injection H as <- <- <- <- <- <-. apply evstep_refl.
  - destruct (fill 8 R Z) as [R1 Z1] eqn:EF. rewrite <- (fill_spec _ _ _ _ _ EF).
    destruct (lenGe 4 R1 || isNilZ Z1)%bool eqn:Eg; [|injection H as <- <- <- <- <- <-; apply evstep_refl].
    destruct (absOC F a R1) as [[[[[inc F2] s2] a2] R2]|] eqn:EA.
    + pose proof (absOC_fill F a R1 Z1 Eg) as EA2. rewrite EA, absOC_eq in EA2.
      destruct a as [a0|]; [|discriminate]. cbn [lin3s8_absorb.absO] in EA2.
      destruct (lin3s8_absorb.absF_sound F s a0 _ inc F2 s2 a2 (R2 ++ matI Z1) l0 (N.to_nat n) Hs Ha EA2)
        as (HF2 & Hs2 & Ha2 & R1r).
      eapply evstep_trans; [exact R1r|].
      replace (N.to_nat inc + N.to_nat n)%nat with (N.to_nat (n + inc)) by lia.
      exact (IH _ _ (Some a2) _ _ _ _ _ _ _ _ _ _ l0 HF2 Hs2 Ha2 H).
    + destruct (absorbStep3C fu F s (phiFNC F s) ((-2)%Z, 0%Z) R1) as [[[[[[inc F2] s2] PS2] dh2] R2]|] eqn:E3.
      * pose proof (step3_fill fu F s (phiFNC F s) ((-2)%Z, 0%Z) R1 Z1 Eg) as E4. rewrite E3, absorbStep3C_eq in E4.
        destruct (lin3s5_absorb.absorbStep3_sound fu F s _ _ _ inc F2 s2 PS2 dh2 (R2 ++ matI Z1) l0 (N.to_nat n) HF Hs
                    (phiFNC_eq F s) E4) as (HF2 & Hs2 & _ & R1r).
        eapply evstep_trans; [exact R1r|].
        replace (N.to_nat inc + N.to_nat n)%nat with (N.to_nat (n + inc)) by lia.
        rewrite anaAC_eq in H.
        exact (IH _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HF2 Hs2 (lin3s8_absorb.anaA_ok F2 s2) H).
      * injection H as <- <- <- <- <- <-. apply evstep_refl.
Qed.
Definition absSv (fu fuel : nat) (v : lmv) (Z : list titem) : option (scfg * N) :=
  match vdec v with
  | Some (Fm, sm) =>
    if (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm))%bool then
    let PS := phiv (vphi v) Fm sm in
    if (list_nat_eqb (vDg v) (fst PS) && tail_eqb (vT v) (snd PS))%bool then
      match absLoopS fu fuel Fm sm (anaAC Fm sm) (vn v) (vR v) Z 0 with
      | (F', s', n', R', Z', O) => None
      | (F', s', n', R', Z', S _) =>
        let PS' := phiFNC F' s' in Some ((lm_out (vL0 v) n' (enc (fst PS')) (snd PS') R', Z'), 0%N)
      end
    else None
    else None
  | None => None
  end.
Definition absSF (fu fuel : nat) : smac := fun sc =>
  let '(c, Z) := sc in match mklmvS c with Some v => absSv fu fuel v Z | None => None end.
Definition absS : smac := absSF lin3s5_absorb.fuA 4096.
Theorem absSF_sound fu fuel : SMSound (absSF fu fuel).
Proof.
  intros [c Z] [c' Z'] k. cbn [absSF].
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (mklmvS_spec _ _ E) as [Hv HX].
  destruct (mklmv_inv _ _ Hv) as (LL & RR & n & L0 & Dg & T & R0 & -> & E1 & E2 & E3 & ->).
  unfold absSv. lmred.
  destruct (decodeW Dg T) as [[Fm sm]|] eqn:Ed; [|discriminate].
  destruct (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm))%bool eqn:Eb; [|discriminate].
  rewrite phiv_eq.
  destruct (list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiFNW2 Fm sm)) &&
            tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 Fm sm)))%bool eqn:Eb'; [|discriminate].
  apply andb_prop in Eb as [HF Hs]. apply andb_prop in Eb' as [E4 E5].
  apply famOKb_sound in HF. apply N.leb_le in Hs. rewrite lin3e0_fastphi.maxSNW_eq in Hs.
  apply list_nat_eqb_eq in E4. apply tail_eqb_eq in E5.
  rewrite lin3e1b_fastphi2.phiFNW2_eq in E4, E5.
  destruct (absLoopS _ _ Fm sm (anaAC Fm sm) n R0 Z 0) as [[[[[F' s'] n'] R'] Z1] st] eqn:EL.
  destruct st as [|st]; [discriminate|].
  intro H. injection H as <- <- <-.
  rewrite anaAC_eq in EL.
  pose proof (absLoopS_sound _ _ Fm sm _ n R0 Z 0 F' s' n' R' Z1 (S st) (den L0 0inf) HF Hs
                (lin3s8_absorb.anaA_ok Fm sm) EL) as Hr.
  rewrite <- E4, <- E5 in Hr.
  pose proof (mklmv_den _ _ (HX (matI Z))) as [HD _]. cbn [vapp vL0 vn vX vT vR mkv] in HD.
  cbn [sden]. rewrite HD. rewrite lm_out_app, lm_out_den, phiFNC_eq, lin3e1b_fastphi2.phiFNW2_eq.
  apply multistep_evstep_iff in Hr. destruct Hr as [t Ht].
  exists t. split; [lia|]. exact Ht.
Qed.
Theorem absS_sound : SMSound absS.
Proof. apply absSF_sound. Qed.
Definition shortR (c : rcfg) : bool := let '(_, _, _, RR) := c in negb (lenGe 2 RR).
Definition peelL (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if shortR c then match unfold1 Z with Some (rs, Z') => Some (((appR c rs, Z'), ZL), 0%N) | None => None end
    else None
  end.
Theorem peelL_sound : LSound peelL.
Proof.
  intros [[c Z] ZL] y k. cbn [peelL].
  destruct (shortR c); [|discriminate].
  destruct (unfold1 Z) as [[rs Z']|] eqn:E; [|discriminate].
  intro H. injection H as <- <-. apply LB_same.
  destruct c as [[[q LL] s] RR]. cbn [sdenL appL appR].
  rewrite (sden_unfold _ Z rs Z' E). reflexivity.
Qed.
