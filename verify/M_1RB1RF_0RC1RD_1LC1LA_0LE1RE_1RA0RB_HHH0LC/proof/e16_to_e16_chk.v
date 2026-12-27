(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert
 d40_to_r20_jumpc m1_to_m2_reent r13_to_r13_tlaw.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s8_chain.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c3_marker lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor.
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
End lin3s8_chain.

Module lin3s6_death.
Import lin3b2_rle lin3b2_sim lin3k_phi lin3b1_jump lin3e0_sim7 lin3s2_train lin3t_round lin3d25_window.
Definition death_quick (c : rcfg) : bool :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        let P := memP Dg in
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) => negb (Z.leb (Z.shiftl 1 (Z.of_nat (2 * P))) (Z.of_N G - UoN P))
        | _ => true
        end
      | None => true
      end
    | None => true
    end
  | _ => true
  end.
End lin3s6_death.

Module lin3s6_kd.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d25_window lin3d27_death lin3b2_rle lin3b2_sim
 lin3b2_fast lin3e0_sim7 lin3s2_train lin3m3_child lin3s8_bor lin3s4_sim.
Definition SWQ (p : nat) : nat := dsum (dg (lin3e1b_fastphi2.blkW2 p (lin3e0_fastphi.LpF p - 1))).
Lemma SWQ_eq p : SWQ p = lin3m2_rcfg.SWF p.
Proof.
  unfold SWQ, lin3m2_rcfg.SWF. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, lin3e0_fastphi.LpF_eq.
  reflexivity.
Qed.
Definition geoK (q : nat) : Z := ((Z.shiftl 1 (Z.of_nat (2 * q + 3)) - 32) / 3)%Z.
Lemma geoK_S q : (1 <= q)%nat -> geoK (S q) = (geoK q + Z.shiftl 1 (Z.of_nat (2 * q + 3)))%Z.
Proof.
  intro Hq. unfold geoK. rewrite !Z.shiftl_1_l.
  replace (Z.of_nat (2 * S q + 3)) with (Z.of_nat (2 * q + 3) + 2)%Z by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 2)%Z with 4%Z.
  replace (2 ^ Z.of_nat (2 * q + 3) * 4 - 32)%Z with ((2 ^ Z.of_nat (2 * q + 3) - 32) + 2 ^ Z.of_nat (2 * q + 3) * 3)%Z
    by ring.
  rewrite Z.div_add by lia. reflexivity.
Qed.
Definition KdC (q : nat) : Z :=
  match q with
  | O => 0%Z
  | S _ => (8 + geoK q - 2 * (Z.of_nat q - 1) - Z.of_nat (SWQ q) + Z.of_nat (SWQ 1))%Z
  end.
Lemma KdC_eq q : KdC q = lin3m2_rcfg.KdF q.
Proof.
  induction q as [|q IH]; [reflexivity|].
  destruct q as [|p].
  - unfold KdC. unfold geoK. cbn. reflexivity.
  - change (lin3m2_rcfg.KdF (S (S p))) with (lin3m2_rcfg.KturnF (S p) + lin3m2_rcfg.KdF (S p))%Z.
    rewrite <- IH. unfold KdC, lin3m2_rcfg.KturnF. rewrite geoK_S by lia. rewrite !SWQ_eq.
    replace (2 * S p + 3)%nat with (2 * S p + 3)%nat by reflexivity. lia.
Qed.
Local Close Scope N_scope.
Definition try_child9F (fs fu fc : nat) (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match decodeW Dg T with
        | Some (FE Pb T', rho) =>
          if (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
              Nat.leb 3 Pb)%bool then
          match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
          | Some ((S0, gbc) :: R1) =>
            match strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1 with
            | Some ((S0, Gr) :: Rt) =>
              match childRun8 fs fu fc (Pb - 1) rho gbc with
              | Some (P', s', uf, inc, cE) =>
                let U := (UoN (Pb - 1) + KdC (Pb - 1) + Z.of_nat uf)%Z in
                if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
                  Some (lm_out L0 (inc + n) (enc (phiON P' s')) t1
                          (pushn S0 (Z.to_N (Z.of_N Gr - Z.of_nat cE - U)) Rt), 0%N)
                else None
              | None => None
              end
            | _ => None
            end
          | _ => None
          end
          else None
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_child9F_sound fs fu fc c c' k : try_child9F fs fu fc c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_child9F]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try discriminate.
  destruct (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
            Nat.leb 3 Pb)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb HPb]. apply andb_prop in Eb as [Eb ED]. apply andb_prop in Eb as [ET _].
  apply tail_eqb_eq in ET. subst T. apply list_nat_eqb_eq in ED. apply Nat.leb_le in HPb.
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc tE)) RR) as [[|[[] gbc] R1]|] eqn:E4; try discriminate.
  destruct (strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1) as [[|[[] Gr] Rt]|] eqn:E5; try discriminate.
  destruct (childRun8 fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|] eqn:EC; [|discriminate].
  rewrite KdC_eq.
  destruct (Z.leb 0 (UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf) &&
            Z.leb (Z.of_nat cE + (UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf)) (Z.of_N Gr))%bool eqn:EU;
    [|discriminate].
  apply andb_prop in EU as [HU0 HU]. apply Z.leb_le in HU0. apply Z.leb_le in HU.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (childRun8_spec _ _ _ _ _ _ _ EC) as [ct Hc].
  destruct (ex_intro (fun P => Pb = S P) (Pb - 1)%nat ltac:(lia)) as [P EP]. subst Pb.
  replace (S P - 1)%nat with P in * by lia.
  rewrite UoN_eq, lin3m2_rcfg.KdF_eq in HU, HU0.
  apply strip_spec in E5. subst R1.
  set (G2 := (N.to_nat Gr - cE)%nat).
  set (g := Z.to_nat (Z.of_N Gr - Z.of_nat cE - (Uout P + Kd P + Z.of_nat uf))).
  pose proof (childChk_run P rho gbc ct P' s' uf inc cE (den L0 0inf) [] (N.to_nat n) G2 g (den Rt 0inf) Hc
                ltac:(unfold G2; lia) ltac:(unfold g, G2; lia)) as R.
  cbn [ls] in R.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) tE _ E1 E4)).
  rewrite lm_out_den, pushn_den.
  assert (EDg : Dg = phiEN (S P) rho).
  { rewrite ED. pose proof (lin3e1b_fastphi2.phiFNW2_eq (FE (S P) tE) rho) as E.
    cbn [lin3e1b_fastphi2.phiFNW2 phiFN] in E. injection E as E. unfold lin3e1b_fastphi2.phiENW2, phiEN. rewrite E. reflexivity. }
  rewrite <- EDg in R.
  cbn [den]. rewrite den_app, rle_cells_den, lin3m3_ovf.WOvN_eq. cbn [den].
  replace (N.to_nat Gr) with (cE + G2)%nat by (unfold G2; lia).
  replace (N.to_nat (Z.to_N (Z.of_N Gr - Z.of_nat cE - (UoN P + lin3m2_rcfg.KdF P + Z.of_nat uf)))) with g
    by (unfold g; rewrite UoN_eq, lin3m2_rcfg.KdF_eq; lia).
  assert (EW : forall X, lin3m2_ahalf.WOv (S P) *> X = D7 (Vpl (S P)) (tc tE *> X)).
  { intro X. unfold D7, lin3m2_ahalf.WOv, Vpl, WP. rewrite rs_flat, Str_app_assoc. reflexivity. }
  rewrite EW.
  replace (N.to_nat (inc + n)) with (N.to_nat inc + N.to_nat n)%nat by lia.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|]. exact Ht.
Qed.
Definition try_deathK (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        let P := memP Dg in
        if memOK P Dg && tail_eqb T t1 then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) =>
          let y := (Z.of_N G - UoN P)%Z in
          let KdP := KdC P in
          if Z.leb KdP y then Some ((C, L0, S1, lin3m2_rcfg.deathRuns y KdP n P Rt), 0%N) else None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma try_deathK_eq c : try_deathK c = lin3m2_rcfg.try_death c.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity. cbn [try_deathK lin3m2_rcfg.try_death].
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  rewrite KdC_eq. reflexivity.
Qed.
Definition try_death3 (c : rcfg) : option (rcfg * N) :=
  if lin3s6_death.death_quick c then None else try_deathK c.
Theorem try_death3_sound : MSound try_death3.
Proof.
  intros c c' k. unfold try_death3. destruct (lin3s6_death.death_quick c); [discriminate|].
  rewrite try_deathK_eq. apply lin3m2_rcfg.try_death_sound.
Qed.
End lin3s6_kd.

Module lin3m3_chain.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3e0_sim7 List Arith Lia ZArith NArith Bool ListNotations.
Lemma ident_cfg l0 n X Y T T' (w : list Sym) r : flat Y ++ tc T' = tc T ++ w ->
  cfgR l0 n X (tc T *> w *> r) = cfgR l0 n (X ++ Y) (tc T' *> r).
Proof.
  intro H. unfold cfgR, CHr. rewrite rs_app.
  assert (E : rs Y (tc T' *> r) = tc T *> w *> r).
  { rewrite rs_flat, <- Str_app_assoc, H, Str_app_assoc. reflexivity. }
  rewrite E. reflexivity.
Qed.
Fixpoint tokz (cs : list Sym) (z : nat) (acc : list rt) : option (list rt * tailT) :=
  match cs with
  | S1 :: S1 :: S1 :: cs' =>
      match z with
      | O => tokz cs' 0 (T0 :: acc)
      | S z' => tokz cs' 0 (T1 :: repeat Tp z' ++ acc)
      end
  | S0 :: cs' => tokz cs' (S z) acc
  | [] => match z with O => Some (rev acc, tE) | _ => None end
  | [S1] => match z with O => Some (rev acc, t1) | _ => None end
  | [S1; S1] => match z with
                | O => Some (rev acc, t11) | S O => Some (rev acc, t011) | S (S O) => Some (rev acc, t0011)
                | _ => None end
  | _ => None
  end.
Fixpoint sym_list_eqb (a b : list Sym) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => sym_eqb x y && sym_list_eqb a' b'
  | _, _ => false
  end.
Lemma sym_list_eqb_eq a : forall b, sym_list_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply sym_eqb_true in H1. subst. f_equal. apply IH, H2.
Qed.
Lemma repeat_lpow (b : Sym) k : repeat b k = [b]^^k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat lpow]. rewrite IH. reflexivity. Qed.
Definition canonF (X : list rt) (T : tailT) : option (fam * N) :=
  match lin3m3_child.rt2dg X 0 with
  | Some Dl =>
    match decodeW Dl T with
    | Some (Fm, sm) =>
      if (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm) && rts_eqb X (enc (fst (lin3e1b_fastphi2.phiFNW2 Fm sm))) &&
          tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 Fm sm)))%bool then Some (Fm, sm) else None
    | None => None
    end
  | None => None
  end.
End lin3m3_chain.

Module lin3s4_iter.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7.
Fixpoint itl (fuel : nat) (X : list rt) (T : tailT) (G : N) (k u : nat) : list rt * tailT * nat * nat :=
  match fuel with
  | O => (X, T, k, u)
  | S f =>
    match roundT X T with
    | Some (Y, T', c) =>
      if N.leb (N.of_nat (u + c)) G then
        match (if (Nat.ltb k 4 || Nat.eqb (Nat.modulo k 32) 0)%bool then lin3m3_chain.canonF Y T' else None) with
        | Some _ => (Y, T', S k, u + c)
        | None => itl f Y T' G (S k) (u + c)
        end
      else (X, T, k, u)
    | None => (X, T, k, u)
    end
  end.
Lemma itl_spec fuel : forall X T G k u X' T' k' u', itl fuel X T G k u = (X', T', k', u') ->
  (u' <= N.to_nat G \/ u' = u) /\
  exists j uj, k' = k + j /\ u' = u + uj /\ iterC j X T = Some (X', T', uj).
Proof.
  induction fuel as [|f IH]; intros X T G k u X' T' k' u' H; cbn [itl] in H.
  - injection H as <- <- <- <-. split; [right; reflexivity|]. exists 0%nat, 0%nat. repeat split; lia.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:ER;
      [|injection H as <- <- <- <-; split; [right; reflexivity|]; exists 0%nat, 0%nat; repeat split; lia].
    destruct (N.leb_spec (N.of_nat (u + c)) G) as [HG|HG];
      [|injection H as <- <- <- <-; split; [right; reflexivity|]; exists 0%nat, 0%nat; repeat split; lia].
    destruct (if (Nat.ltb k 4 || Nat.eqb (Nat.modulo k 32) 0)%bool then lin3m3_chain.canonF Y T1 else None) as [?|].
    + injection H as <- <- <- <-. split; [left; lia|]. exists 1%nat, c. repeat split; try lia.
      cbn [iterC]. rewrite ER. rewrite Nat.add_0_r. reflexivity.
    + destruct (IH _ _ _ _ _ _ _ _ _ H) as [Hu (j & uj & Ek & Eu & HI)].
      split; [destruct Hu; [left; exact H0|left; lia]|].
      exists (S j), (c + uj). repeat split; try lia.
      cbn [iterC]. rewrite ER, HI. reflexivity.
Qed.
Definition maxIter : nat := 20000.
Definition try_iter (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) =>
          match itl maxIter (enc Dg) T G 0 0 with
          | (Z, T', k, u) =>
            if Nat.leb 2 k then
              Some (lm_out L0 (n + 3 * N.of_nat k) Z T' (pushn S0 (G - N.of_nat u) Rt), N.of_nat k)
            else None
          end
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_iter_sound c c' k : try_iter c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_iter]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|[[] G] Rt]|] eqn:E2; try discriminate.
  destruct (itl maxIter (enc Dg) T G 0 0) as [[[Z T'] k0] u] eqn:EI.
  destruct (Nat.leb_spec 2 k0) as [Hk|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (itl_spec _ _ _ _ _ _ _ _ _ _ EI) as [Hu (j & uj & Ek & Eu & HI)].
  cbn [plus] in Ek, Eu. subst j uj.
  assert (HuG : u <= N.to_nat G) by (destruct Hu; lia).
  pose proof (lm_in LL RR n L0 (enc Dg) T _ E1 E2) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE). cbn [den].
  rewrite lm_out_den, pushn_den.
  destruct (iterC_steps k0 (enc Dg) T Z T' u (den L0 0inf) (N.to_nat n) (N.to_nat G - u) (den Rt 0inf) HI)
    as (t & Ht & Hrun).
  replace (u + (N.to_nat G - u)) with (N.to_nat G) in Hrun by lia.
  exists t. split; [lia|].
  replace (N.to_nat (n + 3 * N.of_nat k0)) with (3 * k0 + N.to_nat n) by lia.
  replace (N.to_nat (G - N.of_nat u)) with (N.to_nat G - u) by lia.
  exact Hrun.
Qed.
End lin3s4_iter.

Module lin3s4_ident.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7.
Fixpoint wtakeC (n : nat) (R : list run) (acc : list Sym) : option (list Sym * N * list run) :=
  match n with
  | O => None
  | S n' =>
    match R with
    | (S0, h) :: R' => if (8 <? h)%N then Some (acc, h, R')
                       else if (h =? 0)%N then None else wtakeC n' R' (acc ++ repeat S0 (N.to_nat h))
    | (S1, h) :: R' => if (64 <? h)%N then None else if (h =? 0)%N then None else wtakeC n' R' (acc ++ repeat S1 (N.to_nat h))
    | [] => None
    end
  end.
Lemma wtakeC_spec n : forall R acc w h R', wtakeC n R acc = Some (w, h, R') ->
  acc *> den R 0inf = w *> [S0]^^(N.to_nat h) *> den R' 0inf.
Proof.
  induction n as [|n IH]; intros R acc w h R' Hw; [discriminate|].
  destruct R as [|[b h0] R]; cbn [wtakeC] in Hw; [discriminate|].
  destruct b.
  - destruct (8 <? h0)%N.
    + injection Hw as <- <- <-. reflexivity.
    + destruct (h0 =? 0)%N; [discriminate|]. rewrite <- (IH _ _ _ _ _ Hw). cbn [den].
      rewrite Str_app_assoc, lin3m3_chain.repeat_lpow. reflexivity.
  - destruct (64 <? h0)%N; [discriminate|]. destruct (h0 =? 0)%N; [discriminate|].
    rewrite <- (IH _ _ _ _ _ Hw). cbn [den]. rewrite Str_app_assoc, lin3m3_chain.repeat_lpow. reflexivity.
Qed.
Definition try_ident (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some Rt =>
          match wtakeC 64 Rt [] with
          | Some ([], _, _) => None
          | Some (w, h, R') =>
            let cells := tc T ++ w in
            match lin3m3_chain.tokz cells 0 [] with
            | Some (Y, T') =>
              if lin3m3_chain.sym_list_eqb (flat Y ++ tc T') cells then
                match lin3s4_iter.itl lin3s4_iter.maxIter (enc Dg ++ Y) T' h 0 0 with
                | (Z, T'', k, u) =>
                  if Nat.leb 1 k then
                    Some (lm_out L0 (n + 3 * N.of_nat k) Z T'' (pushn S0 (h - N.of_nat u) R'), N.of_nat k)
                  else None
                end
              else None
            | None => None
            end
          | None => None
          end
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_ident_sound c c' k : try_ident c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_ident]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [Rt|] eqn:E2; [|discriminate].
  destruct (wtakeC 64 Rt []) as [[[w h] R']|] eqn:Ew; [|discriminate].
  destruct w as [|w0 w1]; [discriminate|]. set (w := w0 :: w1) in *.
  destruct (lin3m3_chain.tokz (tc T ++ w) 0 []) as [[Y T']|]; [|discriminate].
  destruct (lin3m3_chain.sym_list_eqb (flat Y ++ tc T') (tc T ++ w)) eqn:Ec; [|discriminate].
  apply lin3m3_chain.sym_list_eqb_eq in Ec.
  destruct (lin3s4_iter.itl lin3s4_iter.maxIter (enc Dg ++ Y) T' h 0 0) as [[[Z T''] k0] u] eqn:EI.
  destruct (Nat.leb_spec 1 k0) as [Hk|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (lin3s4_iter.itl_spec _ _ _ _ _ _ _ _ _ _ EI) as [Hu (j & uj & Ek & Eu & HI)].
  cbn [plus] in Ek, Eu. subst j uj.
  assert (HuG : u <= N.to_nat h) by (destruct Hu; lia).
  pose proof (lm_in LL RR n L0 (enc Dg) T _ E1 E2) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE).
  pose proof (wtakeC_spec 64 Rt [] w h R' Ew) as EW. cbn [Str_app] in EW. rewrite EW.
  rewrite (lin3m3_chain.ident_cfg _ _ _ Y T T' w _ Ec).
  rewrite lm_out_den, pushn_den.
  destruct (iterC_steps k0 (enc Dg ++ Y) T' Z T'' u (den L0 0inf) (N.to_nat n) (N.to_nat h - u) (den R' 0inf) HI)
    as (t & Ht & Hrun).
  replace (u + (N.to_nat h - u)) with (N.to_nat h) in Hrun by lia.
  exists t. split; [lia|].
  replace (N.to_nat (n + 3 * N.of_nat k0)) with (3 * k0 + N.to_nat n) by lia.
  replace (N.to_nat (h - N.of_nat u)) with (N.to_nat h - u) by lia.
  exact Hrun.
Qed.
End lin3s4_ident.

Module lin3s4_guard.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7.
Fixpoint rshort (n : nat) (R : list run) : bool :=
  match n with
  | O => false
  | S n' => match R with
            | [] => true
            | (S0, g) :: R' => if (8 <? g)%N then true else rshort n' R'
            | _ :: R' => rshort n' R'
            end
  end.
Definition wordShort (c : rcfg) : bool :=
  match c with
  | (_, _, _, RR) =>
    match parse7 RR with
    | Some (Dg, T) => match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
                      | Some Rt => rshort 64 Rt
                      | None => false
                      end
    | None => false
    end
  end.
Definition guardedW (f : lin3s4_sim.mac) (c : rcfg) : option (rcfg * N) := if wordShort c then f c else None.
Lemma guardedW_sound f : lin3s4_sim.MSound f -> lin3s4_sim.MSound (guardedW f).
Proof. intros Hf c c' k. unfold guardedW. destruct (wordShort c); [apply Hf|discriminate]. Qed.
End lin3s4_guard.

Module lin3e16_chk.
Definition U16c (P0 uf : nat) : Z := (lin3s9_uo.UoQ P0 + lin3s6_kd.KdC P0 + Z.of_nat uf)%Z.
Lemma U16c_eq P0 uf : U16c P0 uf = (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat uf)%Z.
Proof. unfold U16c. rewrite lin3s9_uo.UoQ_eq, lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. reflexivity. Qed.
End lin3e16_chk.
