(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim d40_to_r20_jumpc e16_to_e16_chk e17_to_e19_step r13_to_r13_tlaw.
From L3 Require lin3r14_win.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3r13_train.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s7_blk lin3s7_cells lin3s7_child lin3s8_chain lin3s8_absorb.
Definition headGap (R : list run) : N := match R with (S0, G) :: _ => G | _ => 0 end.
Fixpoint chRun (F : fam) (s : N) (f : fstate) (R : list run) (m : nat)
  : option (N * fam * N * fstate * list run * list N) :=
  match m with
  | O => Some (0, F, s, f, R, [])
  | S m' =>
    match chO F (Some f) R with
    | Some (inc, F2, s2, f2, R2) =>
      match chRun F2 s2 f2 R2 m' with
      | Some (inc', F3, s3, f3, R3, gs) => Some (inc + inc', F3, s3, f3, R3, headGap R :: gs)
      | None => None
      end
    | None => None
    end
  end.
Theorem chRun_sound m : forall F s f R inc F' s' f' R' gs l0 n, CInv F s (Some f) ->
  chRun F s f R m = Some (inc, F', s', f', R', gs) ->
  famOK F' /\ (s' <= maxSN F')%N /\ CInv F' s' (Some f') /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F' s'))) (tc (snd (phiFN F' s')) *> den R' 0inf).
Proof.
  induction m as [|m IH]; intros F s f R inc F' s' f' R' gs l0 n HC H; cbn [chRun] in H.
  - injection H as <- <- <- <- <- <-.
    destruct f as [[[[LP xm] rho] D] b].
    destruct HC as [(P & -> & -> & HS & HI)|(P & -> & -> & HS & HI)].
    + split; [cbn; auto|]. split.
      * destruct HI as (w & Hok & _ & Hl & Hv & _). cbn [maxSN]. rewrite HS.
        destruct (okW_blk _ Hok) as [Hlt _]. rewrite length_app in Hlt. cbn [length] in Hlt.
        rewrite Nat.add_1_r, Hl, Hv in Hlt. unfold sOf; destruct xm; lia.
      * split; [left; exists P; repeat split; assumption|]. apply evstep_refl.
    + split; [cbn; auto|]. split.
      * destruct HI as (w & Hok & _ & Hl & Hv & _). cbn [maxSN]. rewrite HS.
        destruct (okW_blk _ Hok) as [Hlt _]. rewrite length_app in Hlt. cbn [length] in Hlt.
        rewrite Nat.add_1_r, Hl, Hv in Hlt. lia.
      * split; [right; exists P; repeat split; assumption|]. apply evstep_refl.
  - destruct (chO F (Some f) R) as [[[[[inc1 F2] s2] f2] R2]|] eqn:E1; [|discriminate].
    destruct (chRun F2 s2 f2 R2 m) as [[[[[[inc2 F3] s3] f3] R3] gs3]|] eqn:E2; [|discriminate].
    injection H as <- <- <- <- <- <-.
    destruct (chO_sound F s (Some f) R inc1 F2 s2 f2 R2 l0 n HC E1) as (_ & _ & HC2 & R1).
    destruct (IH _ _ _ _ _ _ _ _ _ _ l0 (N.to_nat inc1 + n)%nat HC2 E2) as (HF3 & Hs3 & HC3 & R2').
    split; [exact HF3|]. split; [exact Hs3|]. split; [exact HC3|].
    eapply evstep_trans; [exact R1|].
    replace (N.to_nat (inc1 + inc2) + n)%nat with (N.to_nat inc2 + (N.to_nat inc1 + n))%nat by lia. exact R2'.
Qed.
Definition fsP (F : fam) : nat := match F with FO P _ | FE P _ | FVE P | FVO P => P end.
Fixpoint abRun (F : fam) (s : N) (a : fstate) (R : list run) (m : nat)
  : option (N * fam * N * fstate * list run * list N) :=
  match m with
  | O => Some (0, F, s, a, R, [])
  | S m' =>
    match absF F a R with
    | Some (inc, F2, s2, a2, R2) =>
      match abRun F2 s2 a2 R2 m' with
      | Some (inc', F3, s3, a3, R3, gs) => Some (inc + inc', F3, s3, a3, R3, (headGap R + 4) :: gs)
      | None => None
      end
    | None => None
    end
  end.
Lemma AInv_maxS F s a : AInv F s a -> famOK F /\ (s <= maxSN F)%N.
Proof.
  destruct a as [[[[LP xm] rho] Dv] b]. intros (P & HP & _ & -> & Hv & _ & HI).
  split; [exact (famPT_ok _ _ HP)|].
  destruct HI as (w & Hok & _ & Hl & Hvw & _).
  destruct (okW_blk _ Hok) as [Hlt _]. rewrite length_app in Hlt. cbn [length] in Hlt.
  rewrite Nat.add_1_r, Hl, Hvw in Hlt. pose proof (vOf_max F P xm rho HP Hlt). lia.
Qed.
Theorem abRun_sound m : forall F s a R inc F' s' a' R' gs l0 n, AInv F s a ->
  abRun F s a R m = Some (inc, F', s', a', R', gs) ->
  famOK F' /\ (s' <= maxSN F')%N /\ AInv F' s' a' /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F' s'))) (tc (snd (phiFN F' s')) *> den R' 0inf).
Proof.
  induction m as [|m IH]; intros F s a R inc F' s' a' R' gs l0 n HA H; cbn [abRun] in H.
  - injection H as <- <- <- <- <- <-. destruct (AInv_maxS _ _ _ HA) as [HF Hs].
    split; [exact HF|]. split; [exact Hs|]. split; [exact HA|]. apply evstep_refl.
  - destruct (absF F a R) as [[[[[inc1 F2] s2] a2] R2]|] eqn:E1; [|discriminate].
    destruct (abRun F2 s2 a2 R2 m) as [[[[[[inc2 F3] s3] a3] R3] gs3]|] eqn:E2; [|discriminate].
    injection H as <- <- <- <- <- <-.
    destruct (AInv_maxS _ _ _ HA) as [_ Hs].
    destruct (absF_sound F s a R inc1 F2 s2 a2 R2 l0 n Hs HA E1) as (_ & _ & HA2 & R1).
    destruct (IH _ _ _ _ _ _ _ _ _ _ l0 (N.to_nat inc1 + n)%nat HA2 E2) as (HF3 & Hs3 & HA3 & R2').
    split; [exact HF3|]. split; [exact Hs3|]. split; [exact HA3|].
    eapply evstep_trans; [exact R1|].
    replace (N.to_nat (inc1 + inc2) + n)%nat with (N.to_nat inc2 + (N.to_nat inc1 + n))%nat by lia. exact R2'.
Qed.
End lin3r13_train.

Module lin3r14_train.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s7_blk lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb lin3r13_tlaw lin3r13_train.
Lemma fastStep8_k P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStep8 P rho D b G = Some (k1, rho2, D2) ->
  3 * k1 + D2 + bD b = G + 2 + D.
Proof.
  intros HI Hf.
  pose proof HI as (w & Hokw & Hnw & Hlw & Hvw & Hsw & Hb).
  destruct (fastStep8_core _ _ _ _ _ _ _ _ HI Hf) as (W & W' & Hok & HlW & HvW & Hok' & HnW' & HlW' & HvW' & Hc &
    HG & Hk & EsD & Hok2 & Ev2).
  assert (EW : W = w ++ [b]).
  { destruct (okW_blk _ Hok) as [_ E1]. destruct (okW_blk _ Hokw) as [_ E2].
    rewrite length_app in E2. cbn [length] in E2. rewrite Nat.add_1_r, Hlw, Hvw in E2.
    rewrite HlW, HvW in E1. congruence. }
  subst W.
  pose proof (cellsW_nf w Hnw) as C1. pose proof (cellsW_nf W' HnW') as C2. rewrite EsD, HlW' in C2.
  rewrite cellsW_app in Hc. rewrite sD_app in Hsw.
  assert (Lw : N.of_nat (length w) + 1 = N.of_nat P) by lia.
  destruct Hb as [->| ->]; cbn [cellsW ccl sD dlt bD] in *; lia.
Qed.
Fixpoint gS2 (gs : list N) : N := match gs with [] => 0 | G :: gs' => G + 2 + gS2 gs' end.
Theorem fsRun_k gs : forall P rho D b k rho' D', InvB P rho D b -> fsRun P rho D b gs = Some (k, rho', D') ->
  3 * k + D' + bD b = gS2 gs + D + bD (lastB b gs).
Proof.
  induction gs as [|G gs IH]; intros P rho D b k rho' D' HI H; cbn [fsRun] in H.
  - injection H as <- <- <-. cbn. lia.
  - destruct (fastStep8 P rho D b G) as [[[k1 rho2] D2]|] eqn:Ef; [|discriminate].
    destruct (fsRun (S P) rho2 D2 pDp gs) as [[[k2 rho3] D3]|] eqn:Er; [|discriminate].
    injection H as <- <- <-.
    pose proof (fastStep8_k _ _ _ _ _ _ _ _ HI Ef) as E1.
    destruct (fastStep8_ok P true rho D b G 0 k1 rho2 D2 HI Ef) as [_ HI2].
    pose proof (IH _ _ _ _ _ _ _ HI2 Er) as E2. cbn [bD] in E2.
    replace (lastB b (G :: gs)) with (lastB pDp gs) by (destruct gs; reflexivity).
    cbn [gS2]. lia.
Qed.
Definition gS2C (p0 m : nat) : N := 2 * 4 ^ N.of_nat (p0 + 2 - m) * ((4 ^ N.of_nat m - 1) / 3).
Lemma gS2_reg m : forall p0, (m <= S p0)%nat -> 3 * gS2 (regGaps p0 m) + 2 * 4 ^ N.of_nat (p0 + 2 - m) =
  2 * 4 ^ N.of_nat (p0 + 2 - m) * 4 ^ N.of_nat m.
Proof.
  induction m as [|m IH]; intros p0 Hm; cbn [regGaps gS2].
  - cbn. lia.
  - destruct p0 as [|p0]; [assert (m = 0%nat) by lia; subst m; cbn; lia|].
    pose proof (IH p0 ltac:(lia)) as E. cbn [Nat.pred].
    pose proof (lin3e0_fastphi.LpN_q (S p0)) as EQ.
    replace (S p0 + 2 - S m)%nat with (p0 + 2 - m)%nat by lia.
    rewrite (pow4_S m). replace (p0 + 2 - m)%nat with (S (p0 + 1 - m)) in * by lia.
    rewrite (pow4_S (p0 + 1 - m)) in *.
    replace (4 ^ N.of_nat (S (S p0))) with (4 ^ N.of_nat (p0 + 1 - m) * 4 ^ N.of_nat (S m))
      in EQ by (rewrite <- N.pow_add_r; f_equal; lia).
    rewrite (pow4_S m) in EQ. nia.
Qed.
Lemma gS2C_eq p0 m : (m <= S p0)%nat -> gS2C p0 m = gS2 (regGaps p0 m).
Proof.
  intro Hm. pose proof (gS2_reg m p0 Hm) as E. unfold gS2C.
  destruct m as [|m]; [cbn [regGaps gS2]; cbn; lia|].
  pose proof (lin3e0_fastphi.LpN_q m) as EQ. rewrite <- EQ.
  replace (3 * LpN m + 1 - 1) with (LpN m * 3) by lia. rewrite N.div_mul by lia.
  rewrite <- EQ in E. nia.
Qed.
Fixpoint regRunsC (p m : nat) : list run :=
  match m with O => [] | S m' => (S0, 6 * LpN p) :: (S1, 6) :: regRunsC (Nat.pred p) m' end.
Definition regRunsA (p m : nat) : list run :=
  match m with O => [] | S m' => (S0, 6 * LpN p - 4) :: (S1, 6) :: regRunsC (Nat.pred p) m' end.
Lemma LpN_ge5 p : (1 <= p)%nat -> 5 <= LpN p.
Proof. intro H. destruct p as [|p]; [lia|]. cbn [LpN]. pose proof (LpN_pos p). lia. Qed.
Fixpoint iter4 (m : nat) (LP : N) : N := match m with O => LP | S m' => iter4 m' (4 * LP + 1) end.
Lemma iter4_LpN m : forall P, iter4 m (LpN P) = LpN (P + m).
Proof. induction m as [|m IH]; intro P; cbn [iter4]; [rewrite Nat.add_0_r; reflexivity|].
  rewrite <- LpN_S, IH. f_equal. lia. Qed.
Fixpoint famSn (m : nat) (F : fam) : fam := match m with O => F | S m' => famSn m' (famS F) end.
Definition isChainFam (F : fam) : bool := match F with FO _ tE | FE _ tE => true | _ => false end.
Lemma chO_reg F (f : fstate) (R : list run) LP xm rho D b p h1 R1 k1 rho2 D2 : f = (LP, xm, rho, D, b) ->
  R = (S0, 6 * LpN p) :: (S1, 6) :: (S0, h1) :: R1 -> isChainFam F = true ->
  fastStep8 (fsP F) rho D b (6 * LpN p) = Some (k1, rho2, D2) -> 9 <= h1 ->
  chO F (Some f) R =
  Some (3 * k1, famS F, vOf (famS F) xm (4 * LP + 1) rho2, (4 * LP + 1, xm, rho2, D2, pDp), pushn S0 h1 R1).
Proof.
  intros -> -> HF Hf Hh. destruct F as [P []|P []| |]; try discriminate; cbn [fsP] in Hf; cbn [chO chF];
    (replace ((6 =? 6) && (8 <? h1))%bool with true by (symmetry; apply andb_true_intro; split; [apply N.eqb_refl | apply N.ltb_lt; lia]));
    rewrite Hf; reflexivity.
Qed.
Lemma chRun_S F s f R m : chRun F s f R (S m) =
  match chO F (Some f) R with
  | Some (inc, F2, s2, f2, R2) =>
    match chRun F2 s2 f2 R2 m with
    | Some (inc', F3, s3, f3, R3, gs) => Some (inc + inc', F3, s3, f3, R3, headGap R :: gs)
    | None => None
    end
  | None => None
  end.
Proof. reflexivity. Qed.
Theorem chRun_reg m : forall p0 F s (f : fstate) (R : list run) LP xm rho D b h R'' k rho' D', f = (LP, xm, rho, D, b) ->
  R = regRunsC p0 m ++ (S0, h) :: R'' -> isChainFam F = true -> (1 <= m <= p0)%nat ->
  fsRun (fsP F) rho D b (regGaps p0 m) = Some (k, rho', D') -> 9 <= h ->
  chRun F s f R m =
  Some (3 * k, famSn m F, vOf (famSn m F) xm (iter4 m LP) rho', (iter4 m LP, xm, rho', D', pDp), pushn S0 h R'',
        regGaps p0 m).
Proof.
  induction m as [|m IH]; intros p0 F s f R LP xm rho D b h R'' k rho' D' -> -> HF Hm Hr Hh; [lia|].
  cbn [regGaps fsRun] in Hr.
  destruct (fastStep8 (fsP F) rho D b (6 * LpN p0)) as [[[k1 rho2] D2]|] eqn:Ef; [|discriminate].
  destruct (fsRun (S (fsP F)) rho2 D2 pDp (regGaps (Nat.pred p0) m)) as [[[k2 rho3] D3]|] eqn:Er; [|discriminate].
  injection Hr as <- <- <-.
  destruct m as [|m].
  - cbn [regGaps fsRun] in Er. injection Er as <- <- <-.
    cbn [regRunsC app chRun]. rewrite (chO_reg F _ _ LP xm rho D b p0 h R'' k1 rho2 D2); [| reflexivity | reflexivity | exact HF | exact Ef | exact Hh].
    cbn [famSn iter4 headGap regGaps]. replace (3 * (k1 + 0)) with (3 * k1 + 0) by lia. reflexivity.
  - cbn [regRunsC app]. rewrite chRun_S.
    destruct (Nat.pred p0) as [|q] eqn:Eq; [lia|].
    cbn [regRunsC app].
    rewrite (chO_reg F _ _ LP xm rho D b p0 (6 * LpN (S q)) ((S1, 6) :: regRunsC (Nat.pred (S q)) m ++ (S0, h) :: R'')
               k1 rho2 D2); [| reflexivity | reflexivity | exact HF | exact Ef | pose proof (LpN_ge5 (S q) ltac:(lia)); lia].
    assert (Ep : pushn S0 (6 * LpN (S q)) ((S1, 6) :: regRunsC (Nat.pred (S q)) m ++ (S0, h) :: R'') =
                 regRunsC (S q) (S m) ++ (S0, h) :: R'').
    { pose proof (LpN_ge5 (S q) ltac:(lia)). cbn [regRunsC app pushn].
      destruct (6 * LpN (S q)) eqn:E6; [lia|]. reflexivity. }
    rewrite Ep.
    assert (HF2 : isChainFam (famS F) = true) by (destruct F as [? []|? []| |]; try discriminate; reflexivity).
    assert (HP2 : fsP (famS F) = S (fsP F)) by (destruct F; reflexivity).
    rewrite <- HP2 in Er.
    rewrite (IH (S q) (famS F) (vOf (famS F) xm (4 * LP + 1) rho2) _ _ (4 * LP + 1) xm rho2 D2 pDp h R'' k2 rho3 D3);
      [| reflexivity | reflexivity | exact HF2 | lia | exact Er | exact Hh].
    cbn [headGap famSn iter4 regGaps]. rewrite <- Eq. replace (3 * k1 + 3 * k2) with (3 * (k1 + k2)) by lia. reflexivity.
Qed.
Definition isAbsFam (F : fam) : bool := match F with FO _ t1 | FE _ t1 => true | _ => false end.
Lemma absF_reg F (a : fstate) (R : list run) LP xm rho D p H1 R1 k1 rho2 D2 : a = (LP, xm, rho, D, pDp) ->
  R = (S0, 6 * LpN p - 4) :: (S1, 6) :: (S0, H1) :: R1 -> isAbsFam F = true -> (2 <= fsP F)%nat ->
  fastStep8 (fsP F) rho D pDp (6 * LpN p) = Some (k1, rho2, D2) -> 4 <= H1 ->
  absF F a R =
  Some (3 * k1, famS F, vOf (famS F) xm (4 * LP + 1) rho2 - 1, (4 * LP + 1, xm, rho2, D2, pDp), pushn S0 (H1 - 4) R1).
Proof.
  intros -> -> HF HP Hf Hh. pose proof (LpN_pos p).
  replace (6 * LpN p - 4 + 4) with (6 * LpN p) by lia.
  destruct F as [P []|P []| |]; try discriminate; cbn [fsP] in Hf, HP; unfold absF; cbn [famPT];
    (replace ((6 =? 6) && (4 <=? H1) && Nat.leb 2 P && isDp pDp)%bool with true
       by (symmetry; repeat (apply andb_true_intro; split); [apply N.eqb_refl | apply N.leb_le; lia | apply Nat.leb_le; lia | reflexivity]));
    replace (6 * LpN p - 4 + 4) with (6 * LpN p) by lia; rewrite Hf; reflexivity.
Qed.
Lemma abRun_S F s a R m : abRun F s a R (S m) =
  match absF F a R with
  | Some (inc, F2, s2, a2, R2) =>
    match abRun F2 s2 a2 R2 m with
    | Some (inc', F3, s3, a3, R3, gs) => Some (inc + inc', F3, s3, a3, R3, (headGap R + 4) :: gs)
    | None => None
    end
  | None => None
  end.
Proof. reflexivity. Qed.
Theorem abRun_reg m : forall p0 F s (a : fstate) (R : list run) LP xm rho D h R'' k rho' D', a = (LP, xm, rho, D, pDp) ->
  R = regRunsA p0 m ++ (S0, h) :: R'' -> isAbsFam F = true -> (2 <= fsP F)%nat -> (1 <= m <= p0)%nat ->
  fsRun (fsP F) rho D pDp (regGaps p0 m) = Some (k, rho', D') -> 4 <= h ->
  abRun F s a R m =
  Some (3 * k, famSn m F, vOf (famSn m F) xm (iter4 m LP) rho' - 1, (iter4 m LP, xm, rho', D', pDp),
        pushn S0 (h - 4) R'', regGaps p0 m).
Proof.
  induction m as [|m IH]; intros p0 F s a R LP xm rho D h R'' k rho' D' -> -> HF HP Hm Hr Hh; [lia|].
  cbn [regGaps fsRun] in Hr.
  destruct (fastStep8 (fsP F) rho D pDp (6 * LpN p0)) as [[[k1 rho2] D2]|] eqn:Ef; [|discriminate].
  destruct (fsRun (S (fsP F)) rho2 D2 pDp (regGaps (Nat.pred p0) m)) as [[[k2 rho3] D3]|] eqn:Er; [|discriminate].
  injection Hr as <- <- <-.
  pose proof (LpN_pos p0) as Hl0.
  assert (HF2 : isAbsFam (famS F) = true) by (destruct F as [? []|? []| |]; try discriminate; reflexivity).
  assert (HP2 : fsP (famS F) = S (fsP F)) by (destruct F; reflexivity).
  destruct m as [|m].
  - cbn [regGaps fsRun] in Er. injection Er as <- <- <-.
    cbn [regRunsA regRunsC app]. rewrite abRun_S.
    rewrite (absF_reg F _ _ LP xm rho D p0 h R'' k1 rho2 D2); [| reflexivity | reflexivity | exact HF | exact HP | exact Ef | exact Hh].
    cbn [abRun famSn iter4 headGap regGaps]. replace (6 * LpN p0 - 4 + 4) with (6 * LpN p0) by lia.
    replace (3 * (k1 + 0)) with (3 * k1 + 0) by lia. reflexivity.
  - cbn [regRunsA regRunsC app]. rewrite abRun_S.
    destruct (Nat.pred p0) as [|q] eqn:Eq; [lia|].
    cbn [regRunsC app].
    rewrite (absF_reg F _ _ LP xm rho D p0 (6 * LpN (S q)) ((S1, 6) :: regRunsC (Nat.pred (S q)) m ++ (S0, h) :: R'')
               k1 rho2 D2); [| reflexivity | reflexivity | exact HF | exact HP | exact Ef | pose proof (LpN_ge5 (S q) ltac:(lia)); lia].
    assert (Ep : pushn S0 (6 * LpN (S q) - 4) ((S1, 6) :: regRunsC (Nat.pred (S q)) m ++ (S0, h) :: R'') =
                 regRunsA (S q) (S m) ++ (S0, h) :: R'').
    { pose proof (LpN_ge5 (S q) ltac:(lia)). cbn [regRunsA regRunsC app pushn].
      destruct (6 * LpN (S q) - 4) eqn:E6; [lia|]. reflexivity. }
    rewrite Ep.
    rewrite <- HP2 in Er.
    rewrite (IH (S q) (famS F) (vOf (famS F) xm (4 * LP + 1) rho2 - 1) _ _ (4 * LP + 1) xm rho2 D2 h R'' k2 rho3 D3);
      [| reflexivity | reflexivity | exact HF2 | lia | lia | exact Er | exact Hh].
    cbn [headGap famSn iter4 regGaps]. rewrite <- Eq. replace (6 * LpN p0 - 4 + 4) with (6 * LpN p0) by lia.
    replace (3 * k1 + 3 * k2) with (3 * (k1 + k2)) by lia. reflexivity.
Qed.
End lin3r14_train.

Module lin3r14_mf.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_child lin3s8_chain lin3r13_tlaw lin3r13_train lin3r14_train.
Definition regState (P : nat) (rho Dv : N) (b : ps) (p0 m : nat) : N * N :=
  let T' := Z.to_N (regT P rho Dv b p0 m) in
  let Dv' := sD (wordT (P + m) T') in
  ((T' + Dv') / 3, Dv').
Lemma regState_ok P rho Dv b p0 m k rho' Dv' : InvB P rho Dv b -> (1 <= m)%nat -> (m <= S p0)%nat ->
  fsRun P rho Dv b (regGaps p0 m) = Some (k, rho', Dv') ->
  regState P rho Dv b p0 m = (rho', Dv') /\ 3 * k = gS2C p0 m + Dv - Dv' - bD b.
Proof.
  intros HI H1 H2 Hr.
  destruct (regTrain_formula _ _ _ _ _ _ _ _ _ HI H1 H2 Hr) as (E1 & _ & _ & _ & E5).
  destruct (fsRun_T _ _ _ _ _ _ _ _ HI Hr) as (_ & _ & Hle).
  pose proof (fsRun_k _ _ _ _ _ _ _ _ HI Hr) as Ek.
  replace (lastB b (regGaps p0 m)) with pDp in Ek by (destruct m; [lia|reflexivity]). cbn [bD] in Ek.
  rewrite <- gS2C_eq in Ek by exact H2.
  assert (ET : Z.to_N (regT P rho Dv b p0 m) = 3 * rho' - Dv') by (rewrite <- E1; apply N2Z.id).
  unfold regState. rewrite ET in *. rewrite E5. split; [|lia].
  f_equal. replace (3 * rho' - Dv' + Dv') with (rho' * 3) by lia. apply N.div_mul. lia.
Qed.
Lemma CInv_InvB F s LP xm rho Dv b : CInv F s (Some (LP, xm, rho, Dv, b)) ->
  isChainFam F = true /\ LP = LpN (fsP F) /\ InvB (fsP F) rho Dv b.
Proof.
  intros [(P & -> & HL & _ & HI)|(P & -> & HL & _ & HI)]; cbn; auto.
Qed.
Local Close Scope N_scope.
End lin3r14_mf.

Module lin3s11_train.
Import lin3k_phi lin3b1_jump lin3b2_rle lin3s7_blk lin3s7_child lin3s8_chain lin3s8_absorb lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train
 lin3r14_mf lin3s11_tape.
Definition SzN (p k : nat) : N := 2 * 4 ^ N.of_nat (S p) * ((16 ^ N.of_nat (S k) - 1) / 15).
Lemma pow_ge1 a n : 1 <= a -> 1 <= a ^ n.
Proof. intro H. induction n as [|n IH] using N.peano_ind; [rewrite N.pow_0_r; lia|]. rewrite N.pow_succ_r'. nia. Qed.
Lemma SzN_eq p k : Z.of_N (SzN p k) = SzC p k.
Proof.
  unfold SzN, SzC, pw. pose proof (pow_ge1 16 (N.of_nat (S k)) ltac:(lia)) as H16.
  rewrite !N2Z.inj_mul, N2Z.inj_div, N2Z.inj_sub, !N2Z.inj_pow by lia. rewrite !nat_N_Z. reflexivity.
Qed.
Lemma uz_sign T0 b p0 k : (0 <=? UzC (Z.of_N (T0 + bD b)) p0 k)%Z = (SzN (p0 - k) k <=? 4 ^ N.of_nat k * (T0 + bD b)).
Proof.
  unfold UzC. rewrite <- SzN_eq.
  replace (pw k * Z.of_N (T0 + bD b))%Z with (Z.of_N (4 ^ N.of_nat k * (T0 + bD b))).
  2:{ unfold pw. rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity. }
  destruct (N.leb_spec (SzN (p0 - k) k) (4 ^ N.of_nat k * (T0 + bD b))) as [H|H].
  - apply Z.leb_le. lia.
  - apply Z.leb_gt. lia.
Qed.
Definition trainChkN (P : nat) (T0 D : N) (b : ps) (p0 M : nat) : bool :=
  let T0' := Z.of_N (T0 + bD b) in
  let Dlo := D + 2 - bD b in
  let J := Jw P M in
  (Nat.leb 1 M && Nat.leb M p0 && (2 * 4 ^ N.of_nat (S p0) <=? T0) &&
   (SzN (p0 - (M - 1)) (M - 1) <=? 4 ^ N.of_nat (M - 1) * (T0 + bD b)) &&
   forallb (fun k => winAny (P + k) (P + k) Dlo (Z.to_N (UzC T0' p0 k))) (seq 0 (Nat.min M J)) &&
   (if Nat.leb M J then true else
      winAny P (P + M) Dlo 0 && forallb (fun p => winAny P (P + M) Dlo (Z.to_N (vwin p J)))
                                    (seq (p0 - M + 1) (S (Nat.min (p0 - J) J) - (p0 - M + 1)))))%bool.
Theorem trainChkN_eq P T0 D b p0 M : trainChkN P T0 D b p0 M = trainChk P T0 D b p0 M.
Proof. unfold trainChkN, trainChk. rewrite uz_sign. reflexivity. Qed.
Definition tSubN (p0 m : nat) : N := 2 * 4 ^ N.of_nat (p0 + 3 - m) * ((16 ^ N.of_nat m - 1) / 15).
Lemma tSubN_eq p0 m : Z.of_N (tSubN p0 m) = tSubC p0 m.
Proof.
  unfold tSubN, tSubC. pose proof (pow_ge1 16 (N.of_nat m) ltac:(lia)) as H16.
  rewrite !N2Z.inj_mul, N2Z.inj_div, N2Z.inj_sub, !N2Z.inj_pow by lia. rewrite !nat_N_Z. reflexivity.
Qed.
Definition regTN (P : nat) (rho D : N) (b : ps) (p0 m : nat) : N := 4 ^ N.of_nat m * (3 * rho - D + bD b) - tSubN p0 m.
Lemma Z2N_sub a b : Z.to_N (Z.of_N a - Z.of_N b) = a - b.
Proof.
  destruct (N.le_ge_cases b a) as [H|H].
  - rewrite <- N2Z.inj_sub by exact H. apply N2Z.id.
  - replace (a - b) with 0 by lia. destruct (Z.of_N a - Z.of_N b)%Z eqn:E; try reflexivity. lia.
Qed.
Lemma regTN_eq P rho D b p0 m : regTN P rho D b p0 m = Z.to_N (regT P rho D b p0 m).
Proof.
  unfold regTN, regT. rewrite <- tSubN_eq.
  replace (4 ^ Z.of_nat m * Z.of_N (3 * rho - D + bD b))%Z with (Z.of_N (4 ^ N.of_nat m * (3 * rho - D + bD b))).
  2:{ rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity. }
  symmetry. apply Z2N_sub.
Qed.
Lemma val4_digit ds : Forall (fun d => d < 4) ds -> forall j, (lin3e0_fastphi.val4 ds / 4 ^ N.of_nat j) mod 4 = nth j ds 0.
Proof.
  induction ds as [|d ds IH]; intros HF j.
  - cbn [lin3e0_fastphi.val4]. rewrite N.Div0.div_0_l. destruct j; reflexivity.
  - inversion HF as [|? ? Hd Hds]; subst. cbn [lin3e0_fastphi.val4]. destruct j as [|j].
    + cbn [nth]. change (4 ^ N.of_nat 0) with 1. rewrite N.div_1_r.
      replace (d + 4 * lin3e0_fastphi.val4 ds) with (d + lin3e0_fastphi.val4 ds * 4) by lia.
      rewrite N.Div0.mod_add. apply N.mod_small. exact Hd.
    + cbn [nth]. rewrite Nat2N.inj_succ, N.pow_succ_r', <- N.Div0.div_div.
      replace ((d + 4 * lin3e0_fastphi.val4 ds) / 4) with (lin3e0_fastphi.val4 ds).
      * apply IH, Hds.
      * replace (d + 4 * lin3e0_fastphi.val4 ds) with (d + lin3e0_fastphi.val4 ds * 4) by lia.
        rewrite N.div_add by lia. rewrite N.div_small by exact Hd. lia.
Qed.
Definition dlo (d : N) : N := dlt (pairOf d).
Fixpoint sumN0 (l : list N) (h : nat) : N := match h with O => 0 | S h' => dlo (nth h' l 0) + sumN0 l h' end.
Fixpoint sumLo (l : list N) (h : nat) (acc : N) {struct h} : N :=
  match h with
  | O => acc
  | S h' => match l with [] => acc + 3 * N.of_nat h | d :: l' => sumLo l' h' (acc + dlo d) end
  end.
Lemma sumN0_cons d l h : sumN0 (d :: l) (S h) = dlo d + sumN0 l h.
Proof. induction h as [|h IH]; [cbn [sumN0 nth]; lia|]. cbn [sumN0 nth] in *. rewrite IH. lia. Qed.
Lemma sumN0_nil h : sumN0 [] h = 3 * N.of_nat h.
Proof.
  induction h as [|h IH]; [reflexivity|]. cbn [sumN0]. rewrite IH.
  replace (nth h (@nil N) 0) with 0 by (destruct h; reflexivity).
  replace (dlo 0) with 3 by reflexivity. rewrite Nat2N.inj_succ. lia.
Qed.
Lemma sumLo_eq h : forall l acc, sumLo l h acc = acc + sumN0 l h.
Proof.
  induction h as [|h IH]; intros l acc; [cbn [sumLo sumN0]; lia|].
  destruct l as [|d l]; cbn [sumLo].
  - rewrite sumN0_nil. reflexivity.
  - rewrite IH, sumN0_cons. lia.
Qed.
Lemma sD_lowW x h : sD (lowW x h) = sumN0 (tl (lin3e0_fastphi.digN x)) h.
Proof.
  destruct (lin3e0_fastphi.digN_spec x) as [Hv HF].
  induction h as [|h IH]; [reflexivity|]. cbn [lowW sD sumN0]. rewrite IH. f_equal.
  unfold dlo. f_equal. rewrite <- Hv at 1. rewrite val4_digit by exact HF.
  destruct (lin3e0_fastphi.digN x); destruct h; reflexivity.
Qed.
Definition sDT (P : nat) (T : N) : N := sumLo (tl (lin3e0_fastphi.digN (T / 4))) (Nat.pred P) 0.
Theorem sDT_eq P T : sDT P T = sD (wordT P T).
Proof. unfold sDT, wordT. rewrite sumLo_eq, sD_app, sD_lowW. cbn [sD dlt]. lia. Qed.
Definition regStateF (P : nat) (rho Dv : N) (b : ps) (p0 m : nat) : N * N :=
  let T' := regTN P rho Dv b p0 m in
  let Dv' := sDT (P + m) T' in
  ((T' + Dv') / 3, Dv').
Theorem regStateF_eq P rho Dv b p0 m : regStateF P rho Dv b p0 m = regState P rho Dv b p0 m.
Proof. unfold regStateF, regState. rewrite regTN_eq, sDT_eq. reflexivity. Qed.
Definition trainStep (F : fam) (f : fstate) (p0 k : nat) : option (N * fam * N * fstate) :=
  let '(LP, xm, rho, Dv, b) := f in
  if (isChainFam F && trainChkN (fsP F) (3 * rho - Dv) Dv b p0 k)%bool then
    let '(rho', Dv') := regStateF (fsP F) rho Dv b p0 k in
    let F' := famSn k F in
    let LP' := lin3e0_fastphi.LpF (fsP F + k) in
    Some (gS2C p0 k + Dv - Dv' - bD b, F', vOf F' xm LP' rho', (LP', xm, rho', Dv', pDp))
  else None.
Theorem trainStep_chRun F s f p0 k h R'' inc F' s' f' : CInv F s (Some f) ->
  trainStep F f p0 k = Some (inc, F', s', f') -> 9 <= h ->
  (1 <= k <= p0)%nat /\
  chRun F s f (regRunsC p0 k ++ (S0, h) :: R'') k = Some (inc, F', s', f', pushn S0 h R'', regGaps p0 k).
Proof.
  destruct f as [[[[LP xm] rho] Dv] bb]. intros HC H Hh. unfold trainStep in H.
  destruct (isChainFam F && trainChkN (fsP F) (3 * rho - Dv) Dv bb p0 k)%bool eqn:Ec; [|discriminate].
  apply andb_prop in Ec as [HF Ek]. rewrite trainChkN_eq in Ek.
  destruct (CInv_InvB _ _ _ _ _ _ _ HC) as (_ & HL & HI).
  destruct (trainChk_sound _ _ _ _ _ _ HI Ek) as (Hm & kk & rho' & Dv' & Hr).
  destruct (regState_ok (fsP F) rho Dv bb p0 k kk rho' Dv' HI ltac:(lia) ltac:(lia) Hr) as [ES Ekk].
  rewrite regStateF_eq, ES in H. injection H as <- <- <- <-.
  split; [exact Hm|].
  rewrite (chRun_reg k p0 F s _ _ LP xm rho Dv bb h R'' kk rho' Dv' eq_refl eq_refl HF Hm Hr Hh).
  rewrite HL, iter4_LpN, lin3e0_fastphi.LpF_eq, Ekk. reflexivity.
Qed.
Lemma regRuns_C p m : regRuns p m = regRunsC p m.
Proof. revert p. induction m as [|m IH]; intro p; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma LpN_pos' p : 1 <= LpN p.
Proof. induction p as [|p IH]; cbn [LpN]; lia. Qed.
Theorem trainStep_items p0 M k Z : (1 <= k)%nat -> (k < M)%nat -> (k < p0)%nat ->
  9 <= 6 * LpN (p0 - k) /\
  matI (TReg p0 M :: Z) = regRunsC p0 k ++ (S0, 6 * LpN (p0 - k)) :: ((S1, 6) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z) /\
  pushn S0 (6 * LpN (p0 - k)) ((S1, 6) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z) = matI (TReg (p0 - k) (M - k) :: Z).
Proof.
  intros H1 H2 H3. split.
  - destruct (p0 - k)%nat as [|q] eqn:E; [lia|]. pose proof (LpN_pos' q). cbn [LpN]. lia.
  - split.
    + cbn [matI]. replace M with (k + (S (M - k - 1)))%nat at 1 by lia.
      rewrite regRuns_add, <- app_assoc, regRuns_C. reflexivity.
    + replace (M - k)%nat with (S (M - k - 1)) by lia. cbn [matI regRuns app].
      pose proof (LpN_pos' (p0 - k)). unfold pushn. destruct (6 * LpN (p0 - k)) eqn:E6; [lia|].
      replace (S (M - k - 1) - 1)%nat with (M - k - 1)%nat by lia. reflexivity.
Qed.
End lin3s11_train.
