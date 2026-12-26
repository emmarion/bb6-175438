From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r19_jump lin3s7_blk lin3s7_cells lin3r20_round lin3r20_jumpc lin3e0_fastphi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Theorem land F s s' U : famOK F -> s <= maxSN F -> s' <= maxSN F -> 1 <= U ->
  (psi F s' = psi F s - Z.of_N U)%Z -> s' <= s /\ usedFN F s (s - s') = U.
Proof.
  intros HF Hs Hs' HU E.
  assert (H : s' <= s).
  { destruct (N.le_gt_cases s' s) as [H|H]; [exact H|exfalso].
    pose proof (psi_mono F s' (s' - s) HF Hs' ltac:(lia)) as M.
    replace (s' - (s' - s)) with s in M by lia. lia. }
  split; [exact H|].
  pose proof (used_psi F s (s - s') HF Hs ltac:(lia)) as U1. replace (s - (s - s')) with s' in U1 by lia. lia.
Qed.
Definition offO (P : nat) (h : N) : N := offR (FO P tE) h.
Definition hvO (P : nat) (h : N) : N := (1 - h) * 4 ^ N.of_nat (S P).
Definition OSt (P : nat) (h : N) (w : list ps) (s : N) : Prop :=
  (h = 0 \/ h = 1) /\ okW w /\ fzl w = true /\ length w = P /\ (1 <= P)%nat /\ 1 <= valW w /\ s = valW w + offO P h.
Lemma OSt_facts P h w s : OSt P h w s ->
  s <= 2 * LpN P /\ 1 <= s /\ hdF (FO P tE) s = h /\ rrF (FO P tE) s = valW w /\ blkN P (valW w) = w /\
  phiON P s = (2 :: N.to_nat h :: dg w ++ [0])%nat /\
  (psi (FO P tE) s = Z.of_N (Tv w) - 4 * Z.of_N (nfrz w) + Z.of_N (hvO P h) - (4 * Z.of_nat P + 9))%Z.
Proof.
  intros (Hh & Hok & Hf & Hl & HP & H1 & ->).
  destruct (okW_blk w Hok) as [Hlt Hb]. rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FO P tE)) by (left; reflexivity).
  destruct (region_ok (FO P tE) h (valW w) HF Hlt H1 ltac:(discriminate) ltac:(intros _; exact Hh))
    as (R1 & R2 & R3 & R4).
  fold (offO P h) in R1, R2, R3, R4. cbn [maxSN] in R4.
  split; [exact R4|]. split; [lia|]. split; [exact R1|]. split; [exact R2|]. split; [exact Hb|].
  split.
  - unfold phiON, offO, offR. cbn [isOdd levF]. rewrite !blkFast_eq.
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    + destruct (N.eqb_spec (valW w + (LpN P + 1)) 0); [lia|].
      destruct (N.leb_spec (valW w + (LpN P + 1)) (LpN P)); [lia|].
      replace (valW w + (LpN P + 1) - LpN P - 1) with (valW w) by lia. rewrite Hb. reflexivity.
    + destruct (N.eqb_spec (valW w + 1) 0); [lia|]. destruct (N.leb_spec (valW w + 1) (LpN P)); [|lia].
      replace (valW w + 1 - 1) with (valW w) by lia. rewrite Hb. reflexivity.
  - rewrite (psi_fam_T (FO P tE) _ HF R4) by (rewrite R2; cbn [levF]; first [exact Hlt | rewrite Hb; exact Hf]).
    rewrite R1, R2, R3. cbn [levF baseF tlen tc length]. rewrite Hb.
    pose proof (LpN_q P) as HL. unfold hvO, offO, offR. cbn [isOdd levF].
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb]; lia.
Qed.
Lemma OSt_land P s h w s' U : s <= 2 * LpN P -> OSt P h w s' -> 1 <= U ->
  (psi (FO P tE) s' = psi (FO P tE) s - Z.of_N U)%Z -> s' <= s /\ usedFN (FO P tE) s (s - s') = U.
Proof.
  intros Hs HS HU E. destruct (OSt_facts _ _ _ _ HS) as (H1 & _).
  exact (land (FO P tE) s s' U (or_introl eq_refl) Hs H1 HU E).
Qed.
Definition ESt (P : nat) (w : list ps) (rho : N) : Prop :=
  okW w /\ fzl w = true /\ length w = P /\ (1 <= P)%nat /\ rho = valW w.
Lemma ESt_facts P w rho : ESt P w rho ->
  rho <= LpN P - 1 /\ phiEN P rho = (2 :: dg w ++ [0])%nat /\
  (psi (FE P tE) rho = Z.of_N (Tv w) - 4 * Z.of_N (nfrz w) - (4 * Z.of_nat P + 8))%Z.
Proof.
  intros (Hok & Hf & Hl & HP & ->).
  destruct (okW_blk w Hok) as [Hlt Hb]. rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FE P tE)) by (left; reflexivity).
  split; [lia|]. split; [unfold phiEN; rewrite blkFast_eq, Hb; reflexivity|].
  rewrite (psi_fam_T (FE P tE) _ HF) by (cbn [maxSN rrF isOdd levF]; first [lia | rewrite Hb; exact Hf]).
  unfold offF. cbn [rrF hdF isOdd levF baseF tlen tc length]. rewrite Hb. lia.
Qed.
