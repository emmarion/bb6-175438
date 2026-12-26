From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c5_res lin3d14_kappa lin3d16_epk lin3d16_seeds lin3d18_frame lin3d18_late lin3d18_even lin3d20_noexit.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma Lp_shift j q : Lp q + 4 * j <= Lp (j + q).
Proof.
  induction j as [|j IH]; [cbn; lia|]. replace (S j + q) with (S (j + q)) by lia. cbn [Lp].
  pose proof (Lp_pos (j + q)). lia.
Qed.
Theorem blk_Drun j : forall q rho, rho < Lp q -> blk (j + q) (j + rho) = repeat pD j ++ blk q rho.
Proof.
  induction j as [|j IH]; intros q rho Hr; [reflexivity|].
  replace (S j + q) with (S (j + q)) by lia. pose proof (Lp_shift j q).
  rewrite (blkS_D (j + q) (S j + rho)) by lia. replace (S j + rho - 1) with (j + rho) by lia.
  rewrite (IH q rho Hr). reflexivity.
Qed.
Fixpoint cv (j : nat) : nat := match j with O => 1 | S j' => Lp (S j') + 1 + cv j' end.
Lemma cv_Z j : 3 * cv j + 2 = Lp (S j) + 2 * j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [cv]. change (Lp (S (S j))) with (4 * Lp (S j) + 1). lia. Qed.
Lemma cv_lt j : cv j + 2 < Lp (S j).
Proof. pose proof (cv_Z j). pose proof (Lp_ge4 (S j)). lia. Qed.
Lemma blk_cv j : blk (S j) (cv j) = repeat pC j ++ [pD].
Proof.
  induction j as [|j IH]; [reflexivity|]. cbn [cv]. pose proof (cv_lt j).
  rewrite (blkS_C (S j)) by lia. replace (Lp (S j) + 1 + cv j - Lp (S j) - 1) with (cv j) by lia.
  rewrite IH. reflexivity.
Qed.
Lemma blk_cv1 j : blk (S j) (cv j + 1) = repeat pC (S j).
Proof.
  induction j as [|j IH]; [reflexivity|]. cbn [cv]. pose proof (cv_lt j).
  rewrite (blkS_C (S j)) by lia. replace (Lp (S j) + 1 + cv j + 1 - Lp (S j) - 1) with (cv j + 1) by lia.
  rewrite IH. reflexivity.
Qed.
Definition rhoA (n' : nat) : nat := 3 * Lp (S n') + 2 + cv n'.
Lemma rhoA_lt n' : rhoA n' + 1 < Lp (S (S n')).
Proof. unfold rhoA. pose proof (cv_lt n'). change (Lp (S (S n'))) with (4 * Lp (S n') + 1). lia. Qed.
Lemma blk_rhoA n' : blk (S (S n')) (rhoA n') = pA :: repeat pC n' ++ [pD].
Proof. unfold rhoA. rewrite blkS_A by lia. replace (3 * Lp (S n') + 2 + cv n' - 3 * Lp (S n') - 2) with (cv n') by lia.
  rewrite blk_cv. reflexivity. Qed.
Lemma blk_rhoA1 n' : blk (S (S n')) (rhoA n' + 1) = pA :: repeat pC (S n').
Proof. unfold rhoA. rewrite blkS_A by lia. replace (3 * Lp (S n') + 2 + cv n' + 1 - 3 * Lp (S n') - 2) with (cv n' + 1) by lia.
  rewrite blk_cv1. reflexivity. Qed.
Definition sA (n : nat) : nat :=
  match n with O => 18 | S n' => (pk n - S (S n')) + rhoA n' + 2 end.
Lemma pk_S n' : pk (S n') = 46 * Lp n' + 13.
Proof. reflexivity. Qed.
Lemma pk_ge n : 13 <= pk n.
Proof. destruct n; cbn [pk]; [lia|]. pose proof (Lp_pos n). lia. Qed.
Lemma sA_range n : 2 <= sA n /\ sA n <= Lp (pk n).
Proof.
  destruct n as [|n'].
  - split; [cbn; lia|]. cbn [sA pk]. pose proof (Lp_ge4 13). lia.
  - cbn [sA]. pose proof (rhoA_lt n') as Hr. rewrite pk_S. pose proof (Lp_pos n').
    split; [lia|].
    pose proof (Lp_shift (46 * Lp n' + 13 - S (S n')) (S (S n'))) as Hs.
    assert (Hq : S (S n') <= 46 * Lp n' + 13) by (pose proof (Lp_ge4 n'); lia).
    replace (46 * Lp n' + 13 - S (S n') + S (S n')) with (46 * Lp n' + 13) in Hs by lia. lia.
Qed.
Lemma q_le n' : S (S n') <= pk (S n').
Proof. rewrite pk_S. pose proof (Lp_ge4 n'). lia. Qed.
Theorem blk_eA_X n' : blk (pk (S n')) (sA (S n') - 1) = repeat pD (pk (S n') - S (S n')) ++ pA :: repeat pC (S n').
Proof.
  pose proof (q_le n'). cbn [sA].
  replace (pk (S n') - S (S n') + rhoA n' + 2 - 1) with ((pk (S n') - S (S n')) + (rhoA n' + 1)) by lia.
  replace (pk (S n')) with ((pk (S n') - S (S n')) + S (S n')) at 1 by lia.
  rewrite blk_Drun by (pose proof (rhoA_lt n'); lia). rewrite blk_rhoA1. reflexivity.
Qed.
Theorem blk_eA_R n' : blk (pk (S n')) (sA (S n') - 2) = repeat pD (pk (S n') - S (S n')) ++ pA :: repeat pC n' ++ [pD].
Proof.
  pose proof (q_le n'). cbn [sA].
  replace (pk (S n') - S (S n') + rhoA n' + 2 - 2) with ((pk (S n') - S (S n')) + rhoA n') by lia.
  replace (pk (S n')) with ((pk (S n') - S (S n')) + S (S n')) at 1 by lia.
  rewrite blk_Drun by (pose proof (rhoA_lt n'); lia). rewrite blk_rhoA. reflexivity.
Qed.
Theorem blk_eA1_X : blk 13 17 = repeat pD 11 ++ [pC; pDp].
Proof. change (blk 13 17) with (blk (11 + 2) (11 + 6)). rewrite blk_Drun by (cbn; lia). reflexivity. Qed.
Theorem blk_eA1_R : blk 13 16 = repeat pD 12 ++ [pB].
Proof. change (blk 13 16) with (blk (11 + 2) (11 + 5)). rewrite blk_Drun by (cbn; lia). reflexivity. Qed.
Lemma dsum_repC k : dsum (dg (repeat pC k)) = 0.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. exact IH. Qed.
Lemma UO_head1 P s : 1 <= s <= Lp P ->
  (UO P t1 s = 3 * Z.of_nat s + 1 + Z.of_nat (SW P) - Z.of_nat (dsum (dg (blk P (s - 1)))))%Z.
Proof. exact (U_low P s). Qed.
Theorem U_eA n : (UO (pk n) t1 (sA n) = 1 - eAk n)%Z /\ (UO (pk n) t1 (sA n - 1) = UO (pk n) t1 (sA n) - 4)%Z.
Proof.
  destruct (sA_range n) as [H1 H2].
  rewrite (UO_head1 (pk n) (sA n)) by lia. rewrite (UO_head1 (pk n) (sA n - 1)) by lia.
  pose proof (e_pkn n) as He. unfold lin3d14_kappa.e in He.
  destruct n as [|n'].
  - cbn [Nat.eqb] in He. cbn [sA pk] in *. replace (18 - 1) with 17 by reflexivity. replace (17 - 1) with 16 by reflexivity.
    rewrite blk_eA1_X, blk_eA1_R. destruct level1 as (_ & _ & HA & _). rewrite HA. cbn [pk] in He.
    rewrite !dsum_dg_app, !dsum_rep_pD. cbn [dg pdig app dsum]. lia.
  - cbn [Nat.eqb] in He. replace (sA (S n') - 1 - 1) with (sA (S n') - 2) by lia.
    rewrite blk_eA_X, blk_eA_R. rewrite !dsum_dg_app, !dsum_rep_pD. cbn [dg app dsum pdig].
    rewrite !dsum_dg_app, ?dsum_repC. cbn [dg pdig app dsum]. rewrite ?dsum_repC.
    pose proof (level_closed n') as L. cbn zeta in L. destruct L as (_ & _ & _ & HA & _). rewrite HA.
    pose proof (q_le n') as Hq. pose proof (cv_Z n') as Hc. pose proof (rhoA_lt n').
    unfold sA, rhoA in *. rewrite pk_S in *. change (Lp (S n')) with (4 * Lp n' + 1) in *. lia.
Qed.
Theorem contact_unique P s s' : 1 <= s -> 1 <= s' -> s <= 2 * Lp P -> s' <= 2 * Lp P ->
  UO P t1 s = UO P t1 s' -> (UO P t1 (s - 1) < UO P t1 s)%Z -> (UO P t1 (s' - 1) < UO P t1 s')%Z -> s = s'.
Proof.
  intros H1 H2 H3 H4 HE Hs Hs'.
  destruct (Nat.lt_total s s') as [Hlt | [Heq | Hgt]]; [| exact Heq |].
  - pose proof (UO_mono P s (s' - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (UO_mono P s' (s - 1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma Forall_nobd_D j l : Forall (fun y => bd y = false) l -> Forall (fun y => bd y = false) (repeat pD j ++ l).
Proof. intro H. apply Forall_app. split; [apply Forall_forall; intros x Hx; apply repeat_spec in Hx; subst; reflexivity | exact H]. Qed.
Lemma Forall_nobd_C k : Forall (fun y => bd y = false) (repeat pC k).
Proof. apply Forall_forall; intros x Hx; apply repeat_spec in Hx; subst; reflexivity. Qed.
Theorem C1_at_sA n : C1at (phiO (pk n) (sA n - 1)).
Proof.
  destruct (sA_range n) as [H1 H2]. unfold phiO.
  replace (sA n - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (sA n - 1 <=? Lp (pk n)) with true by (symmetry; apply Nat.leb_le; lia).
  replace (sA n - 1 - 1) with (sA n - 2) by lia.
  destruct n as [|n'].
  - cbn [sA pk]. change (18 - 2) with 16. rewrite blk_eA1_R.
    exists 1, (repeat pD 11), pD, pB. split; [reflexivity|]. split; [lia|].
    change (repeat pD 11 ++ [pD]) with (repeat pD 11 ++ [pD]). apply Forall_nobd_D. repeat constructor.
  - rewrite blk_eA_R.
    destruct (exists_last (l := pA :: repeat pC n') ltac:(discriminate)) as (w1 & y1 & Ew).
    exists 1, (repeat pD (pk (S n') - S (S n')) ++ w1), y1, pD. split.
    + rewrite <- !app_assoc. cbn [app]. f_equal. f_equal. f_equal. f_equal.
      change (pA :: repeat pC n' ++ [pD]) with ((pA :: repeat pC n') ++ [pD]). rewrite Ew, <- app_assoc. reflexivity.
    + split; [lia|]. rewrite <- app_assoc, <- Ew. apply Forall_nobd_D. constructor; [reflexivity | apply Forall_nobd_C].
Qed.
