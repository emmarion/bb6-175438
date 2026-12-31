(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List ZArith Lia.
From L3 Require Import b2_to_s3_walk r_to_t_count.
From L3 Require lin3c1_entry lin3d14_kappa.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3d16_comp.
Import lin3b1_jump lin3t_round lin3d14_kappa.
Local Open Scope Z_scope.

Lemma tlen_t1 : tlen t1 = 1%nat. Proof. reflexivity. Qed.
Definition Sc (P : nat) : Z := 3 - Z.of_nat (cellsF (FO P t1) 0).
Definition Fc (P : nat) : Z := 9 + beta P - Z.of_nat (cellsF (FO (S P) t1) 0).
Theorem S_closed P : 2 * Sc P = - (7 * Z.of_nat (2 * P + 3) + 1) - 2 * e P.
Proof. unfold Sc, e. rewrite cells_FO0, tlen_t1. lia. Qed.
Theorem F_closed P : Fc P = - 8 * Z.of_nat (2 * P + 3) + 7 - 4 * e P.
Proof.
  unfold Fc, e, beta. rewrite cells_FO0, tlen_t1. lia.
Qed.
Definition Tthr (P : nat) : Z := 3 * Z.of_nat P + 2 + e P.
End lin3d16_comp.

Module lin3c3_train.
Import lin3r_round lin3t_round lin3g_lang2 lin3k_phi lin3c3_marker.
Lemma enc_pair_app H w x : enc (2 :: H ++ dg (w ++ [x]) ++ [0]) = enc (2 :: H ++ dg w) ++ enc (pdig x ++ [0]).
Proof.
  rewrite dg_app. cbn [dg]. rewrite app_nil_r, <- enc_app. f_equal. cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma enc_pair_base H w : enc (2 :: H ++ dg w ++ [0]) = enc (2 :: H ++ dg w) ++ [T0].
Proof.
  change [T0] with (enc [0]). rewrite <- enc_app. f_equal. cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem t1_g0_pair H w l0 n r :
  cfgR l0 n (enc (2 :: H ++ dg w ++ [0])) (tc t1 *> [S0]^^0 *> mk6 *> r) =
  cfgR l0 n (enc (2 :: H ++ dg (w ++ [pC]) ++ [0])) (tc t1 *> r).
Proof.
  rewrite (mark_ident _ t1 0 [T0; T0] t1 l0 n r eq_refl). f_equal.
  rewrite enc_pair_app, enc_pair_base, <- app_assoc. reflexivity.
Qed.
Lemma bodyA_enc D : bodyA (enc D) = true.
Proof.
  induction D as [|d D IH]; [reflexivity|]. cbn [enc]. destruct d as [|k]; cbn [dt].
  - cbn [app bodyA]. exact IH.
  - rewrite <- app_assoc. apply bodyA_rep. exact IH.
Qed.
End lin3c3_train.

Module lin3d18_frame.
Import lin3t_round lin3k_phi lin3d14_kappa.
Export lin3d14_kappa (UO, UO_formula, UO_round).
Lemma round_c04 H w T : Forall (fun x => x <= 1) H -> T = tE \/ T = t1 ->
  exists Y c, roundT (enc (2 :: H ++ dg w ++ [0])) T = Some (Y, T, c) /\ (c = 0 \/ c = 4).
Proof.
  intros HH HT. rewrite (bridge H w T HH HT). destruct (rnd w) as [[w' c] e].
  eexists _, _. split; [reflexivity|]. destruct e; auto.
Qed.
Lemma phiO_pairform P s : 1 <= s <= 2 * Lp P -> exists h w, h <= 1 /\ phiO P s = 2 :: [h] ++ dg w ++ [0].
Proof.
  intro Hs. unfold phiO. replace (s =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  destruct (s <=? Lp P); eexists _, _; split; [| reflexivity | | reflexivity]; lia.
Qed.
Lemma conjO_c04 P s T : T = tE \/ T = t1 -> 1 <= s <= 2 * Lp P ->
  exists c, roundT (enc (phiO P s)) T = Some (enc (phiO P (s - 1)), T, c) /\ (c = 0 \/ c = 4).
Proof.
  intros HT Hs. destruct (conjO P s T HT Hs) as [c Hc]. exists c. split; [exact Hc|].
  destruct (phiO_pairform P s Hs) as (h & w & Hh & E). rewrite E in Hc.
  destruct (round_c04 [h] w T (Forall_cons _ Hh (Forall_nil _)) HT) as (Y & c' & HR & Hc'). rewrite Hc in HR.
  inversion HR; subst. exact Hc'.
Qed.
Lemma UO_step P T s : T = tE \/ T = t1 -> 1 <= s <= 2 * Lp P ->
  exists c, (UO P T s = UO P T (s - 1) + Z.of_nat c)%Z /\ (c = 0 \/ c = 4) /\
            roundT (enc (phiO P s)) T = Some (enc (phiO P (s - 1)), T, c).
Proof.
  intros HT Hs. destruct (conjO_c04 P s T HT Hs) as (c & Hc & Hc4). exists c.
  split; [|split; [exact Hc4 | exact Hc]]. rewrite (UO_round _ _ _ _ _ HT Hc). lia.
Qed.
Lemma UO_zero P T : UO P T 0 = 0%Z.
Proof. unfold UO. lia. Qed.
Theorem UO_mod4 P T s : T = tE \/ T = t1 -> s <= 2 * Lp P -> exists k, UO P T s = (4 * Z.of_nat k)%Z.
Proof.
  intros HT. induction s as [|s IH]; intro Hs.
  - exists 0. rewrite UO_zero. reflexivity.
  - destruct (UO_step P T (S s) HT ltac:(lia)) as (c & E & Hc & _). replace (S s - 1) with s in E by lia.
    destruct (IH ltac:(lia)) as [k Hk]. destruct Hc as [-> | ->]; [exists k | exists (S k)]; rewrite E, Hk; lia.
Qed.
Lemma UO_nonneg P T s : T = tE \/ T = t1 -> s <= 2 * Lp P -> (0 <= UO P T s)%Z.
Proof. intros HT Hs. destruct (UO_mod4 P T s HT Hs) as [k ->]. lia. Qed.
Theorem first_contact P T s0 (e : Z) : T = tE \/ T = t1 -> s0 <= 2 * Lp P -> (e < 0)%Z -> (0 <= UO P T s0 + e)%Z ->
  exists s, 1 <= s <= s0 /\ (0 <= UO P T s + e < 4)%Z /\ UO P T (s - 1) = (UO P T s - 4)%Z /\
            roundT (enc (phiO P s)) T = Some (enc (phiO P (s - 1)), T, 4).
Proof.
  intros HT Hs0 He. induction s0 as [|s IH]; intro H0.
  - rewrite UO_zero in H0. lia.
  - destruct (UO_step P T (S s) HT ltac:(lia)) as (c & E & Hc & HR). replace (S s - 1) with s in E, HR by lia.
    destruct (Z_le_gt_dec 0 (UO P T s + e)) as [Hp|Hn].
    + destruct (IH ltac:(lia) Hp) as (s' & Hs' & Hg & HU & HR'). exists s'. split; [lia|]. auto.
    +
      destruct Hc as [-> | ->]; [lia|]. exists (S s). replace (S s - 1) with s by lia.
      split; [lia|]. split; [lia|]. split; [lia | exact HR].
Qed.
End lin3d18_frame.

Module lin3d18_comp.
Import lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame.
(* Vreg counts the cells up to the end of the register and what is left of its life. gterm is what a contact with g blanks left adds. *)
Definition Vreg (P n s : nat) : Z := (Z.of_nat (n + 4) + Z.of_nat (cellsF (FO P t1) s) + UO P t1 s)%Z.
Definition gterm (g : nat) : Z := (3 + 3 * Z.of_nat g + dq1 g)%Z.
Lemma cellsFO P T s : cellsF (FO P T) s = rl (enc (phiO P s)) + tlen T.
Proof. reflexivity. Qed.
End lin3d18_comp.

Module lin3d18_late.
Import lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d18_frame.
Lemma Lp_ge p : p + 1 <= Lp p.
Proof. induction p as [|p IH]; cbn [Lp]; lia. Qed.
Theorem blk_late : forall rho P, rho < P ->
  blk P rho = repeat pD rho ++ pDp :: blk (P - rho - 1) (Lp (P - rho - 1) - 1).
Proof.
  induction rho as [|rho IH]; intros P HP; destruct P as [|p]; try lia.
  - rewrite blkS_0. cbn [repeat app]. replace (S p - 0 - 1) with p by lia. reflexivity.
  - pose proof (Lp_ge p). rewrite (blkS_D p (S rho)) by lia. replace (S rho - 1) with rho by lia.
    rewrite (IH p ltac:(lia)). cbn [repeat app]. replace (S p - S rho - 1) with (p - rho - 1) by lia. reflexivity.
Qed.
Theorem blk_full : forall P, blk P P = repeat pD P.
Proof.
  induction P as [|p IH]; [reflexivity|]. pose proof (Lp_ge p).
  rewrite (blkS_D p (S p)) by lia. replace (S p - 1) with p by lia. rewrite IH. reflexivity.
Qed.
Lemma climb1 j z :
  rw (repeat pD (S j) ++ pDp :: z) = repeat pD j ++ pDp :: rw (pDp :: z) /\
  cyo (repeat pD (S j) ++ pDp :: z) = false.
Proof.
  induction j as [|j [E Hc]].
  - cbn [repeat app]. rewrite rw_cons, !cyo_cons by discriminate. split; reflexivity.
  - change (repeat pD (S (S j)) ++ pDp :: z) with (pD :: (repeat pD (S j) ++ pDp :: z)).
    rewrite rw_cons, cyo_cons by discriminate. rewrite Hc, E. split; reflexivity.
Qed.
Theorem climb j : forall z, cc j (repeat pD j ++ pDp :: z) = 0 /\
  exists z', itw j (repeat pD j ++ pDp :: z) = pDp :: z' /\ cyo (pDp :: z') = true.
Proof.
  induction j as [|j IH]; intro z.
  - split; [reflexivity|]. exists z. split; [reflexivity|]. rewrite cyo_cons by discriminate. reflexivity.
  - destruct (climb1 j z) as [E C]. cbn [cc itw]. rewrite C, E. exact (IH (rw (pDp :: z))).
Qed.
Lemma round_22 D T : roundT (enc (2 :: 2 :: D)) T = Some (enc (1 :: 0 :: D), T, 0).
Proof. reflexivity. Qed.
Lemma dsum_rep_pD j : dsum (dg (repeat pD j)) = j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. lia. Qed.
Lemma dsum_dg_app u v : dsum (dg (u ++ v)) = dsum (dg u) + dsum (dg v).
Proof. rewrite dg_app, dsum_app. reflexivity. Qed.
Lemma cellsF_FO_dsum P s : cellsF (FO P t1) s = dsum (phiO P s) + 3 * (2 * P + 3) + 1.
Proof. rewrite cellsF_dsum. cbn [phiF fst snd]. rewrite len_phiO. reflexivity. Qed.
Theorem U_P P : 1 <= P -> (UO P t1 P = 3 * Z.of_nat P + e P)%Z.
Proof.
  intro HP. pose proof (Lp_ge P). rewrite UO_formula by lia.
  rewrite dsum_phiO0. unfold phiO. replace (P =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (P <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia).
  rewrite (blk_late (P - 1) P) by lia. replace (P - (P - 1) - 1) with 0 by lia. cbn [blk].
  cbn [dsum]. rewrite dsum_app, dsum_dg_app, dsum_rep_pD. cbn [dg pdig app dsum]. unfold e. lia.
Qed.
Theorem U_P1 P : 1 <= P -> (UO P t1 (S P) = UO P t1 P + 4)%Z.
Proof.
  intro HP. pose proof (Lp_ge P). rewrite (U_P P HP). rewrite UO_formula by lia.
  rewrite dsum_phiO0. unfold phiO. replace (S P =? 0) with false by reflexivity.
  replace (S P <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia).
  replace (S P - 1) with P by lia. rewrite blk_full. cbn [dsum]. rewrite dsum_app, dsum_rep_pD. cbn [dsum]. unfold e. lia.
Qed.
Lemma UO_mono P s s' : s <= s' -> s' <= 2 * Lp P -> (UO P t1 s <= UO P t1 s')%Z.
Proof.
  intros H1. induction s' as [|s' IH]; intro H2.
  - replace s with 0 by lia. lia.
  - destruct (Nat.eq_dec s (S s')) as [->|Hne]; [lia|].
    destruct (UO_step P t1 (S s') (or_intror eq_refl) ltac:(lia)) as (c & E & _ & _).
    replace (S s' - 1) with s' in E by lia. specialize (IH ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3d18_late.

Module lin3d16_epk.
Import lin3k_phi lin3b1_jump lin3d14_kappa.
Lemma Lp_ge4 n : 4 * n + 1 <= Lp n.
Proof. induction n as [|n IH]; cbn [Lp]; lia. Qed.
Lemma blk_tailC n : 1 <= n -> blk n (n + 1) = repeat pD (n - 1) ++ [pC].
Proof.
  induction n as [|n IH]; intro H; [lia|].
  destruct n as [|m].
  - reflexivity.
  - rewrite (blkS_D (S m) (S (S m) + 1)) by (pose proof (Lp_ge4 (S m)); lia).
    replace (S (S m) + 1 - 1) with (S m + 1) by lia. rewrite IH by lia.
    replace (S (S m) - 1) with (S (S m - 1)) by lia. reflexivity.
Qed.
Theorem blk_pk n : 1 <= n ->
  blk (n + 3) (18 * Lp n + n + 10) = [pC; pD; pB] ++ repeat pD (n - 1) ++ [pC].
Proof.
  intro Hn. pose proof (Lp_ge4 n) as H4.
  replace (n + 3) with (S (S (S n))) by lia.
  assert (L1 : Lp (S n) = 4 * Lp n + 1) by reflexivity.
  assert (L2 : Lp (S (S n)) = 16 * Lp n + 5) by (cbn [Lp]; lia).
  rewrite (blkS_C (S (S n))) by (rewrite L2; lia). rewrite L2.
  replace (18 * Lp n + n + 10 - (16 * Lp n + 5) - 1) with (2 * Lp n + n + 4) by lia.
  rewrite (blkS_D (S n)) by (rewrite L1; lia).
  replace (2 * Lp n + n + 4 - 1) with (2 * Lp n + n + 3) by lia.
  rewrite (blkS_B n) by lia.
  replace (2 * Lp n + n + 3 - 2 * Lp n - 2) with (n + 1) by lia.
  rewrite blk_tailC by exact Hn. reflexivity.
Qed.
Lemma Lp3 n : Lp (n + 3) = 64 * Lp n + 21.
Proof. replace (n + 3) with (S (S (S n))) by lia. cbn [Lp]. lia. Qed.
Theorem SW_pk n : 1 <= n -> SW (46 * Lp n + 13) = 46 * Lp n + 12.
Proof.
  intro Hn. pose proof (Lp_ge4 n) as H4.
  set (j := 46 * Lp n + 10 - n).
  replace (46 * Lp n + 13) with (j + (n + 3)) by (unfold j; lia).
  rewrite (SW_arun j (n + 3)) by (rewrite Lp3; unfold j; lia).
  rewrite Lp3. replace (64 * Lp n + 21 - (1 + j)) with (18 * Lp n + n + 10) by (unfold j; lia).
  rewrite blk_pk by exact Hn. rewrite !lin3d18_late.dsum_dg_app, lin3d18_late.dsum_rep_pD. cbn [dg pdig app dsum]. unfold j. lia.
Qed.
Theorem e_pk n : 1 <= n -> e (46 * Lp n + 13) = (-1)%Z.
Proof. intro Hn. unfold e. rewrite SW_pk by exact Hn. lia. Qed.
Theorem e_p1 : e 13 = 1%Z.
Proof.
  unfold e. replace 13 with (11 + 2) by reflexivity. rewrite (SW_arun 11 2) by (cbn; lia).
  vm_compute. reflexivity.
Qed.
Theorem e_p2 : e 59 = (-1)%Z.
Proof.
  unfold e. replace 59 with (56 + 3) by reflexivity. rewrite (SW_arun 56 3) by (cbn; lia).
  vm_compute. reflexivity.
Qed.
Theorem e_pk_all n : e (46 * Lp n + 13) = (-1)%Z.
Proof. destruct n as [|n]; [exact e_p2 | apply e_pk; lia]. Qed.
End lin3d16_epk.

Module lin3d16_seeds.
Import lin3k_phi lin3d14_kappa lin3d16_epk lin3d16_comp.
Local Open Scope Z_scope.
Definition pk (n : nat) : nat := match n with O => 13 | S n' => 46 * Lp n' + 13 end.
Definition muk (n : nat) : Z := 2 * Z.of_nat (pk n) + 3.
Definition dk (n : nat) : Z := 12 * 4 ^ Z.of_nat (S n).
Definition eAk (n : nat) : Z := Sc (pk n) + dk n.
Definition eBk (n : nat) : Z := - 3 * eAk n + Fc (pk n) + 24 + dk n.
Definition zm2 (n : nat) : Z := eAk n - 6.
Definition z0k (n : nat) : Z := 4 * zm2 n - 3 * eBk n.
Definition z1k (n : nat) : Z := 4 * eBk n - 3 * z0k n.
Definition ok_ (n : nat) : Z := eBk n - zm2 n.
Definition ck (n : nat) : Z := z1k n - eBk n.
Lemma e_pkn n : e (pk n) = if Nat.eqb n 0 then 1 else -1.
Proof. destruct n as [|n]; [exact e_p1 | apply e_pk_all]. Qed.
Lemma q_Lp n : 4 ^ Z.of_nat (S (S n)) = 12 * Z.of_nat (Lp n) + 4.
Proof. pose proof (Lp_Z n) as H. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. Qed.
Theorem eA_form n : 2 * eAk n = - (7 * muk n + 1) - 2 * e (pk n) + 2 * dk n.
Proof. unfold eAk, muk. pose proof (S_closed (pk n)). replace (Z.of_nat (2 * pk n + 3)) with (2 * Z.of_nat (pk n) + 3) in * by lia. lia. Qed.
Theorem eB_form n : 2 * eBk n = 5 * muk n + 65 - 2 * e (pk n) - 4 * dk n.
Proof.
  unfold eBk. pose proof (eA_form n) as H. pose proof (F_closed (pk n)) as HF. unfold muk in *.
  replace (Z.of_nat (2 * pk n + 3)) with (2 * Z.of_nat (pk n) + 3) in * by lia. lia.
Qed.
Theorem level_closed n : let a := Z.of_nat (Lp n) in
  muk (S n) = 92 * a + 29 /\ dk (S n) = 144 * a + 48 /\ Tthr (pk (S n)) = 138 * a + 40 /\
  eAk (S n) = - 53 - 178 * a /\ eBk (S n) = 10 - 58 * a /\
  z0k (S n) = - 266 - 538 * a /\ z1k (S n) = 838 + 1382 * a /\
  ok_ (S n) = 69 + 120 * a /\ ck (S n) = 828 + 1440 * a.
Proof.
  intro a. pose proof (e_pk_all n) as E. pose proof (q_Lp n) as Q.
  pose proof (eA_form (S n)) as HA. pose proof (eB_form (S n)) as HB.
  assert (Hmu : muk (S n) = 92 * a + 29) by (unfold muk, pk, a; rewrite Nat2Z.inj_add, Nat2Z.inj_mul; lia).
  assert (Hd : dk (S n) = 144 * a + 48) by (unfold dk; rewrite Q; unfold a; lia).
  unfold pk in *. rewrite E in *. rewrite Hmu, Hd in *.
  assert (HT : Tthr (46 * Lp n + 13) = 138 * a + 40)
    by (unfold Tthr; rewrite E, Nat2Z.inj_add, Nat2Z.inj_mul; unfold a; lia).
  unfold ck, ok_, z1k, z0k, zm2. cbn [pk]. rewrite HT. repeat split; lia.
Qed.
End lin3d16_seeds.
