From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_val lin3e17_any lin3e82_word lin3e51_wakef lin3e93_frz lin3e93_sweep lin3e107_cons lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e136_frz lin3e98_frz0.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma ew_blk q rho : rho < Lp q -> (Ew (blk q rho) + Z.of_N (cellsW (blk q rho)) + 2 * Z.of_nat q = 3 * Z.of_nat rho)%Z.
Proof.
  intro H. assert (HN : (N.of_nat rho < LpN q)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk q rho)) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E3.
  rewrite Ew_Ev, blk_len in E3. rewrite <- blkN_eq in E3 at 1. rewrite idx_blkN in E3 by exact HN. lia.
Qed.
Lemma tlen_dts P : 1 <= P -> tlenN (dtsN P) = 4 * P + 2 * Lp P - 2.
Proof.
  induction P as [|P IH]; intro H; [lia|]. destruct P as [|P]; [reflexivity|].
  specialize (IH ltac:(lia)). remember (S P) as Q. cbn [dtsN tlenN Lp]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq.
  pose proof (Lp_pos Q). lia.
Qed.
Lemma word_cells P g : 1 <= P -> length (fzBL P (Nfz P + g)) = length (fbL P g) + 6 * Lp P + 6.
Proof.
  intro H. rewrite fbL_len, (tlen_dts P H). unfold fzBL. rewrite !length_app, len_p1, len_p1, flat_len.
  pose proof (frz_room0 P) as R. pose proof (Lp_pos P). cbn [rl rtl] in *. lia.
Qed.
Definition polyL (q : nat) : nat := 4 * (mf q + 1) + 12 * q + 12.
Theorem wake_refreeze h q Iv W G P1 g : 2 <= q -> 1 <= P1 -> Rep (KE, [h], q, Iv) W G -> bres Iv = 3 ->
  let L := (Iv + 3 + Z.of_nat h * p4 (S q))%Z in let F := (-2 * Iv - 4 + 8 * p4 q)%Z in let I1 := (F - Z.of_nat (6 * Lp P1))%Z in
  (8 <= L)%Z -> (2 * L + Z.of_nat (polyL q) <= 8 * p4 q * (Z.of_nat h + 1))%Z ->
  polyL q + 12 * S q <= 6 * Lp P1 -> (Z.of_nat (polyL q + 12 * S q) <= F)%Z -> (0 <= gfrz (S q) I1)%Z ->
  forall l K n r, exists Zc,
    cfgK KE [h] W (ls l K) n ([S0]^^(N.to_nat G) *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB q ([S0]^^(Z.to_nat (gfrz (S q) I1)) *> fbehind P1 g r)) /\
    (Z.of_nat Zc = Z.of_nat (n + cl KE [h] W + N.to_nat G) + F - 4 * Z.of_nat q - 2)%Z.
Proof.
  intros Hq HP HR HB L F I1 HL HU HM HF HY l K n r.
  assert (Hh : h <= 1) by (destruct HR as (_ & _ & HH & _); cbn [hok] in HH; apply Nat.leb_le; exact HH).
  assert (EV : lval [h] q Iv = L) by (unfold lval, L; rewrite HB; cbn [hv]; lia).
  destruct (landingC KE [h] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EV in EL. rewrite HB in *.
  unfold polyL in *. rewrite ?p4_eq in *.
  destruct (frozen_tE_g3_law_hd P1 HP (Nfz P1) g (frz_room0 P1) h X Hh ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
    as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
  rewrite LX in *.
  assert (HR1 : Rep (KE, [], S q, I1) Z (N.of_nat (6 * Lp P1 - c))).
  { split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|]. unfold I1, F in *. rewrite ?p4_eq in *. lia. }
  destruct (R (ls l K) n (fzB P1 ([S0]^^(Nfz P1 + g) *> r))) as (n' & R' & Q').
  destruct (freeze_P KE (S q) I1 Z (N.of_nat (6 * Lp P1 - c)) ltac:(discriminate) ltac:(lia) HR1
              ltac:(unfold I1; lia) ltac:(lia) HY l K (3 * kk + n') (fbehind P1 g r)) as (Zc & RF & QF).
  assert (RC : forall l0 r0, cfgK KE [h] X l0 n' (([S0]^^3 ++ fzBL P1 (Nfz P1 + g)) *> r0) -[tm]->*
                             cfgK KE [] Z l0 (3 * kk + n') (([S0]^^(6 * Lp P1 - c) ++ fbL P1 g) *> r0)).
  { intros l0 r0. rewrite !Str_app_assoc, <- fzB_L, <- fbehind_L. apply RL. }
  apply conserve_K in RC. rewrite !length_app, !len_p1, (word_cells P1 g HP) in RC.
  exists Zc. split.
  - eapply evstep_trans; [exact R'|]. eapply evstep_trans; [apply RL|].
    rewrite Nat2N.id in RF. replace (S q - 1) with q in RF by lia. apply progress_evstep. exact RF.
  - rewrite QF. cbn [kT tlen tc length]. unfold I1. cbn [tlen tc length kT] in *. change Sym with sym in *. lia.
Qed.
