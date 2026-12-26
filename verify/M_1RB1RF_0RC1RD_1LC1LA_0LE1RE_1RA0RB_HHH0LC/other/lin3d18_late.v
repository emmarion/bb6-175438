From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d16_comp lin3d18_frame.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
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
Lemma cr_cons x w : x <> pBp -> cr (x :: w) = cy x.
Proof. intro Hx. unfold cr. rewrite rnd_cons by exact Hx. reflexivity. Qed.
Lemma climb1 j z : exists z', r1 (repeat pD (S j) ++ pDp :: z) = repeat pD j ++ pDp :: z' /\
  cr (repeat pD (S j) ++ pDp :: z) = false.
Proof.
  induction j as [|j IH].
  - cbn [repeat app]. rewrite r1_cons by discriminate. rewrite cr_cons by discriminate.
    rewrite cr_cons by discriminate. cbn [cy pinc pre]. exists (r1 (pDp :: z)). split; reflexivity.
  - destruct IH as (z' & E & Hc). change (repeat pD (S (S j)) ++ pDp :: z) with (pD :: (repeat pD (S j) ++ pDp :: z)).
    rewrite r1_cons by discriminate. rewrite Hc, E. cbn [pre]. exists z'. split; [reflexivity|].
    rewrite cr_cons by discriminate. reflexivity.
Qed.
Theorem climb j : forall z, ccount j (repeat pD j ++ pDp :: z) = 0 /\
  exists z', iterw j (repeat pD j ++ pDp :: z) = pDp :: z' /\ cr (pDp :: z') = true.
Proof.
  induction j as [|j IH]; intro z.
  - split; [reflexivity|]. exists z. split; [reflexivity|]. rewrite cr_cons by discriminate. reflexivity.
  - destruct (climb1 j z) as (z1 & E & Hc).
    destruct (IH z1) as [H0 (z' & Ei & Hcr)].
    split.
    + rewrite ccount_S_in, Hc, E. exact H0.
    + exists z'. rewrite iterw_S_in, E. split; [exact Ei | exact Hcr].
Qed.
Lemma round_22 D T : roundT (enc (2 :: 2 :: D)) T = Some (enc (1 :: 0 :: D), T, 0).
Proof. reflexivity. Qed.
Lemma phiO_late P s : 1 <= s <= P ->
  phiO P s = 2 :: 1 :: dg (repeat pD (s - 1) ++ pDp :: blk (P - (s - 1) - 1) (Lp (P - (s - 1) - 1) - 1)) ++ [0].
Proof.
  intro Hs. pose proof (Lp_ge P). unfold phiO.
  replace (s =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (s <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia).
  rewrite (blk_late (s - 1) P) by lia. reflexivity.
Qed.
Lemma app_climb j z x : repeat pD j ++ pDp :: z ++ [x] = (repeat pD j ++ pDp :: z) ++ [x].
Proof. rewrite <- app_assoc. reflexivity. Qed.
Lemma dsum_rep_pD j : dsum (dg (repeat pD j)) = j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. lia. Qed.
Lemma dsum_dg_app u v : dsum (dg (u ++ v)) = dsum (dg u) + dsum (dg v).
Proof. rewrite dg_app, dsum_app. reflexivity. Qed.
Lemma cellsF_FO_dsum P s : cellsF (FO P t1) s = dsum (phiO P s) + 3 * (2 * P + 3) + 1.
Proof. rewrite cellsF_dsum. cbn [phiF fst snd]. rewrite len_phiO. reflexivity. Qed.
Lemma UO_formula P s : s <= 2 * Lp P ->
  (UO P t1 s = 3 * Z.of_nat s + Z.of_nat (dsum (phiO P 0)) - Z.of_nat (dsum (phiO P s)))%Z.
Proof.
  intro Hs. unfold UO. assert (HF : famOK (FO P t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO P t1) s HF ltac:(cbn [maxS]; lia)) as HU. unfold encF in HU. cbn [phiF fst snd] in HU.
  rewrite HU. pose proof (usedF_eq (FO P t1) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as HE.
  replace (s - s) with 0 in HE by lia. rewrite !cellsF_FO_dsum in HE. lia.
Qed.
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
Theorem Tthr_U P : (Tthr P = 3 * Z.of_nat P + 2 + e P)%Z.
Proof. reflexivity. Qed.
