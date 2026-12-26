From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s7_blk lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb lin3r13_tlaw lin3r13_train.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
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
