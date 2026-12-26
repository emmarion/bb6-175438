From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c3_marker lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition chF (P : nat) (f : fstate) (R : list run) : option (N * fstate * list run) :=
  let '(LP, xm, rho, Dv, b) := f in
  match R with
  | (S0, G) :: (S1, m) :: (S0, h) :: R' =>
    if ((m =? 6)%N && (8 <? h)%N)%bool then
      match fastStep8 P rho Dv b G with
      | Some (k1, rho2, D2) => Some ((3 * k1)%N, ((4 * LP + 1)%N, xm, rho2, D2, pDp), pushn S0 h R')
      | None => None
      end
    else None
  | _ => None
  end.
Theorem chF_sound P s f R inc f2 R2 l0 n : FInv P s (Some f) -> chF P f R = Some (inc, f2, R2) ->
  let '(LP2, xm2, rho2, _, _) := f2 in
  FInv (S P) (sOf xm2 LP2 rho2) (Some f2) /\
  cfgR l0 n (enc (phiON P s)) (den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (phiON (S P) (sOf xm2 LP2 rho2))) (den R2 0inf).
Proof.
  destruct f as [[[[LP xm] rho] D] b]. intros (-> & -> & HI). unfold chF.
  destruct R as [|[[] G] [|[[] m] [|[[] h] R']]]; try discriminate.
  destruct ((m =? 6)%N && (8 <? h)%N)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Em _]. apply N.eqb_eq in Em. subst m.
  destruct (fastStep8 P rho D b G) as [[[k1 rho2] D2]|] eqn:Ef; [|discriminate].
  intro E. injection E as Ei Ef2 ER2.
  assert (Ei' : inc = (3 * k1)%N) by (rewrite <- Ei; reflexivity).
  assert (Ef2' : f2 = (LpN (S P), xm, rho2, D2, pDp)) by (rewrite <- Ef2; reflexivity).
  clear Ei Ef2. subst inc f2 R2.
  destruct (fastStep8_ok P xm rho D b G 0%N k1 rho2 D2 HI Ef) as [_ HI2].
  destruct (fastStep8_core _ _ _ _ _ _ _ _ HI Ef) as (W & W' & Hok & HlW & HvW & Hok' & HnW' & HlW' & HvW' & Hc &
    HG & Hk & EsD & Hok2 & Ev2).
  split; [split; [reflexivity | split; [reflexivity | exact HI2]]|].
  destruct (okW_blk W Hok) as [HltW HbW]. rewrite HlW, HvW in HbW, HltW.
  destruct (okW_blk W' Hok') as [HltW' HbW']. rewrite HlW' in HbW', HltW'.
  destruct (okW_blk (W' ++ [pDp]) Hok2) as [HltW2 HbW2].
  rewrite length_app, HlW', Ev2 in HbW2, HltW2. cbn [length] in HbW2, HltW2. rewrite Nat.add_1_r in HbW2, HltW2.
  set (s := sOf xm (LpN P) rho).
  assert (Es : (s - k1)%N = sOf xm (LpN P) (valW W')) by (unfold s, sOf; destruct xm; lia).
  pose proof (cellsO_blk P xm rho HltW) as C1. rewrite HbW in C1. fold s in C1.
  pose proof (cellsO_blk P xm (valW W') HltW') as C2. rewrite HbW' in C2. rewrite <- Es in C2.
  assert (Hks : (k1 <= s)%N) by (unfold s, sOf; destruct xm; lia).
  assert (Hs : (s <= maxSN (FO P tE))%N) by (cbn [maxSN]; unfold s, sOf; destruct xm; lia).
  assert (Hu : usedFN (FO P tE) s k1 = (G - 2)%N) by (unfold usedFN; rewrite C1, C2; lia).
  assert (Hub : (usedFN (FO P tE) s k1 <= G)%N) by lia.
  destruct (phi_jump_N (FO P tE) s k1 G l0 n (mk6 *> [S0]^^(N.to_nat h) *> den R' 0inf) ltac:(cbn; auto) Hs Hks Hub)
    as (t1' & _ & Rj).
  rewrite Hu in Rj. replace (G - (G - 2))%N with 2%N in Rj by lia. cbn [phiFN fst snd] in Rj.
  rewrite (mark_ident (enc (phiON P (s - k1))) tE 2 (dgt 2 ++ [T0]) tE _ _ _ eq_refl) in Rj.
  assert (EY : enc (phiON P (s - k1)) ++ dgt 2 ++ [T0] = enc (phiON (S P) (sOf xm (LpN (S P)) rho2))).
  { rewrite Es, phiON_sOf by exact HltW'. rewrite phiON_sOf by exact HltW2.
    rewrite HbW', HbW2, dg_app.
    change (dgt 2 ++ [T0]) with (enc [2%nat; 0%nat]). rewrite <- enc_app. f_equal.
    cbn [pdig dg app]. rewrite <- !app_assoc. cbn [app]. reflexivity. }
  rewrite EY in Rj.
  cbn [den]. change ([S1]^^(N.to_nat 6)) with mk6.
  change (enc (phiON P s)) with (enc (fst (phiFN (FO P tE) s))).
  change (den R' 0inf) with (tc (snd (phiFN (FO P tE) s)) *> den R' 0inf) at 1.
  change ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> den R' 0inf)
    with (tc (snd (phiFN (FO P tE) s)) *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> den R' 0inf).
  eapply evstep_trans; [apply (without_counter _ _ _ _ Rj)|].
  rewrite pushn_den. change (tc tE *> [S0]^^(N.to_nat h) *> den R' 0inf) with ([S0]^^(N.to_nat h) *> den R' 0inf).
  replace (3 * N.to_nat k1 + n)%nat with (N.to_nat (3 * k1) + n)%nat by lia.
  apply evstep_refl.
Qed.
Definition FInvE (P : nat) (s : N) (f : option fstate) : Prop :=
  match f with
  | None => True
  | Some (LP, xm, rho, Dv, b) => LP = LpN P /\ s = rho /\ InvB P rho Dv b
  end.
Definition anaE (P : nat) (s : N) : option fstate :=
  let LP := lin3e0_fastphi.LpF P in
  if (s <? LP)%N then
    let W := lin3e1b_fastphi2.blkW2 P s in
    let b := last W pA in
    if (Nat.ltb 0 P && nfb (removelast W) && isDDp b)%bool then Some (LP, true, s, sD W, b) else None
  else None.
Lemma anaE_ok P s : FInvE P s (anaE P s).
Proof.
  unfold anaE. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.ltb_spec s (LpN P)) as [Hr|]; [|exact I].
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq.
  destruct (Nat.ltb 0 P && nfb (removelast (blkN P s)) && isDDp (last (blkN P s) pA))%bool eqn:E; [|exact I].
  apply andb_prop in E as [E Hb]. apply andb_prop in E as [HP Hn]. apply Nat.ltb_lt in HP.
  set (W := blkN P s) in *.
  assert (HW : W <> []) by (intro E; pose proof (blkN_length P s) as HL; fold W in HL; rewrite E in HL; cbn in HL; lia).
  pose proof (app_removelast_last pA HW) as EW.
  assert (Hf : fzl W = true) by (rewrite EW; apply fzl_nfb; exact Hn).
  destruct (blk_okW P s Hr Hf) as [Hok Hv]. fold W in Hok, Hv.
  split; [reflexivity|]. split; [reflexivity|].
  exists (removelast W). rewrite <- EW. repeat split; try assumption.
  - exact (nfb_NF _ Hn).
  - pose proof (blkN_length P s) as HL. fold W in HL. rewrite EW, length_app in HL. cbn in HL. lia.
  - destruct (last W pA); cbn in Hb; try discriminate; auto.
Qed.
Lemma phiEN_blk P rho : phiEN P rho = (2 :: dg (blkN P rho) ++ [0])%nat.
Proof. unfold phiEN. rewrite blkFast_eq. reflexivity. Qed.
Theorem chFE_sound P s f R inc f2 R2 l0 n : FInvE P s (Some f) -> chF P f R = Some (inc, f2, R2) ->
  let '(LP2, xm2, rho2, _, _) := f2 in
  FInvE (S P) rho2 (Some f2) /\
  cfgR l0 n (enc (phiEN P s)) (den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (phiEN (S P) rho2)) (den R2 0inf).
Proof.
  destruct f as [[[[LP xm] rho] D] b]. intros (-> & -> & HI). unfold chF.
  destruct R as [|[[] G] [|[[] m] [|[[] h] R']]]; try discriminate.
  destruct ((m =? 6)%N && (8 <? h)%N)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Em _]. apply N.eqb_eq in Em. subst m.
  destruct (fastStep8 P rho D b G) as [[[k1 rho2] D2]|] eqn:Ef; [|discriminate].
  intro E. injection E as Ei Ef2 ER2.
  assert (Ei' : inc = (3 * k1)%N) by (rewrite <- Ei; reflexivity).
  assert (Ef2' : f2 = (LpN (S P), xm, rho2, D2, pDp)) by (rewrite <- Ef2; reflexivity).
  clear Ei Ef2. subst inc f2 R2.
  destruct (fastStep8_ok P xm rho D b G 0%N k1 rho2 D2 HI Ef) as [_ HI2].
  destruct (fastStep8_core _ _ _ _ _ _ _ _ HI Ef) as (W & W' & Hok & HlW & HvW & Hok' & HnW' & HlW' & HvW' & Hc &
    HG & Hk & EsD & Hok2 & Ev2).
  split; [split; [reflexivity | split; [reflexivity | exact HI2]]|].
  destruct (okW_blk W Hok) as [HltW HbW]. rewrite HlW, HvW in HbW, HltW.
  destruct (okW_blk W' Hok') as [HltW' HbW']. rewrite HlW' in HbW', HltW'.
  destruct (okW_blk (W' ++ [pDp]) Hok2) as [HltW2 HbW2].
  rewrite length_app, HlW', Ev2 in HbW2, HltW2. cbn [length] in HbW2, HltW2. rewrite Nat.add_1_r in HbW2, HltW2.
  assert (Es : (rho - k1)%N = valW W') by lia.
  pose proof (cellsE_blk P rho) as C1. rewrite HbW in C1.
  pose proof (cellsE_blk P (valW W')) as C2. rewrite HbW' in C2. rewrite <- Es in C2.
  assert (Hks : (k1 <= rho)%N) by lia.
  assert (Hs : (rho <= maxSN (FE P tE))%N) by (cbn [maxSN]; lia).
  assert (Hu : usedFN (FE P tE) rho k1 = (G - 2)%N) by (unfold usedFN; rewrite C1, C2; lia).
  assert (Hub : (usedFN (FE P tE) rho k1 <= G)%N) by lia.
  destruct (phi_jump_N (FE P tE) rho k1 G l0 n (mk6 *> [S0]^^(N.to_nat h) *> den R' 0inf) ltac:(cbn; auto) Hs Hks Hub)
    as (t1' & _ & Rj).
  rewrite Hu in Rj. replace (G - (G - 2))%N with 2%N in Rj by lia. cbn [phiFN fst snd] in Rj.
  rewrite (mark_ident (enc (phiEN P (rho - k1))) tE 2 (dgt 2 ++ [T0]) tE _ _ _ eq_refl) in Rj.
  assert (EY : enc (phiEN P (rho - k1)) ++ dgt 2 ++ [T0] = enc (phiEN (S P) rho2)).
  { rewrite Es, !phiEN_blk. rewrite HbW', HbW2, dg_app.
    change (dgt 2 ++ [T0]) with (enc [2%nat; 0%nat]). rewrite <- enc_app. f_equal.
    cbn [pdig dg app]. rewrite <- !app_assoc. cbn [app]. reflexivity. }
  rewrite EY in Rj.
  cbn [den]. change ([S1]^^(N.to_nat 6)) with mk6.
  change (enc (phiEN P rho)) with (enc (fst (phiFN (FE P tE) rho))).
  change ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> den R' 0inf)
    with (tc (snd (phiFN (FE P tE) rho)) *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> den R' 0inf).
  eapply evstep_trans; [apply (without_counter _ _ _ _ Rj)|].
  rewrite pushn_den. change (tc tE *> [S0]^^(N.to_nat h) *> den R' 0inf) with ([S0]^^(N.to_nat h) *> den R' 0inf).
  replace (3 * N.to_nat k1 + n)%nat with (N.to_nat (3 * k1) + n)%nat by lia.
  apply evstep_refl.
Qed.
Definition CInv (F : fam) (s : N) (f : option fstate) : Prop :=
  match f with
  | None => True
  | Some _ => (exists P, F = FO P tE /\ FInv P s f) \/ (exists P, F = FE P tE /\ FInvE P s f)
  end.
Definition anaC (F : fam) (s : N) : option fstate :=
  match F with FO P tE => anaS P s | FE P tE => anaE P s | _ => None end.
Lemma anaC_ok F s : CInv F s (anaC F s).
Proof.
  destruct F as [P T|P T|P|P]; try exact I; destruct T; try exact I; cbn [anaC].
  - pose proof (anaE_ok P s) as H. destruct (anaE P s); [|exact I]. right. exists P. auto.
  - pose proof (anaS_ok P s) as H. destruct (anaS P s); [|exact I]. left. exists P. auto.
Qed.
Definition chO (F : fam) (f : option fstate) (R : list run) : option (N * fam * N * fstate * list run) :=
  match F, f with
  | FO P tE, Some f0 =>
    match chF P f0 R with
    | Some (inc, f2, R2) => let '(LP2, xm2, rho2, _, _) := f2 in Some (inc, FO (S P) tE, sOf xm2 LP2 rho2, f2, R2)
    | None => None
    end
  | FE P tE, Some f0 =>
    match chF P f0 R with
    | Some (inc, f2, R2) => let '(LP2, xm2, rho2, _, _) := f2 in Some (inc, FE (S P) tE, rho2, f2, R2)
    | None => None
    end
  | _, _ => None
  end.
Lemma chO_sound F s f R inc F2 s2 f2 R2 l0 n : CInv F s f -> chO F f R = Some (inc, F2, s2, f2, R2) ->
  famOK F2 /\ (s2 <= maxSN F2)%N /\ CInv F2 s2 (Some f2) /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F2 s2))) (tc (snd (phiFN F2 s2)) *> den R2 0inf).
Proof.
  destruct f as [f0|]; [|destruct F as [? []|? []| |]; discriminate].
  intros [(P & -> & HI)|(P & -> & HI)]; cbn [chO].
  - destruct (chF P f0 R) as [[[inc0 f3] R3]|] eqn:E; [|discriminate].
    pose proof (chF_sound P s f0 R inc0 f3 R3 l0 n HI E) as H.
    destruct f3 as [[[[LP2 xm2] rho2] D2] b2].
    intro E2. injection E2 as <- <- <- <- <-. destruct H as [HI2 Hr].
    split; [cbn; auto|]. split.
    + destruct HI2 as (-> & _ & (w & Hok & _ & Hl & Hv & _)). cbn [maxSN].
      destruct (okW_blk _ Hok) as [Hlt _]. rewrite length_app in Hlt. cbn [length] in Hlt.
      rewrite Nat.add_1_r, Hl, Hv in Hlt. unfold sOf; destruct xm2; lia.
    + split; [left; exists (S P); split; [reflexivity | exact HI2]|]. exact Hr.
  - destruct (chF P f0 R) as [[[inc0 f3] R3]|] eqn:E; [|discriminate].
    pose proof (chFE_sound P s f0 R inc0 f3 R3 l0 n HI E) as H.
    destruct f3 as [[[[LP2 xm2] rho2] D2] b2].
    intro E2. injection E2 as <- <- <- <- <-. destruct H as [HI2 Hr].
    split; [cbn; auto|]. split.
    + destruct HI2 as (-> & _ & (w & Hok & _ & Hl & Hv & _)). cbn [maxSN].
      destruct (okW_blk _ Hok) as [Hlt _]. rewrite length_app in Hlt. cbn [length] in Hlt.
      rewrite Nat.add_1_r, Hl, Hv in Hlt. lia.
    + split; [right; exists (S P); split; [reflexivity | exact HI2]|]. exact Hr.
Qed.
