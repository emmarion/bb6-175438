(* 15 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure d28_to_d44_partial s_collision_to_shed.
From L3 Require lin3d14_kappa.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3d16_comp.
Import lin3b1_jump lin3t_round lin3d14_kappa.
Local Open Scope Z_scope.
Lemma cells_FO0 P T : cellsF (FO P T) 0 = (6 * P + 9 + 4 + SW P + tlen T)%nat.
Proof. rewrite cellsF_dsum. cbn [phiF fst snd]. rewrite len_phiO, dsum_phiO0. lia. Qed.
Lemma tlen_t1 : tlen t1 = 1%nat. Proof. reflexivity. Qed.
Definition Sc (P : nat) : Z := 3 - Z.of_nat (cellsF (FO P t1) 0).
Definition Fc (P : nat) : Z := 9 + beta (FO P t1) - Z.of_nat (cellsF (FO (S P) t1) 0).
Theorem S_closed P : 2 * Sc P = - (7 * Z.of_nat (2 * P + 3) + 1) - 2 * e P.
Proof. unfold Sc, e. rewrite cells_FO0, tlen_t1. lia. Qed.
Theorem F_closed P : Fc P = - 8 * Z.of_nat (2 * P + 3) + 7 - 4 * e P.
Proof.
  unfold Fc, e. rewrite (beta_FO P t1 ltac:(right; reflexivity)). rewrite cells_FO0, tlen_t1.
  rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, !Nat2Z.inj_succ. lia.
Qed.
Definition Tthr (P : nat) : Z := 3 * Z.of_nat P + 2 + e P.
End lin3d16_comp.

Module lin3c3_train.
Import lin3r_round lin3t_round lin3g_lang2 lin3k_phi lin3b1_jump lin3c3_marker.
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
Theorem t1_g2_pair H w W K : enc (2 :: H ++ dg w ++ [0]) = Tp :: T1 :: W -> sweepE [3] W = End K ->
  mcontact (enc (2 :: H ++ dg w ++ [0])) t1 2 = roundT (enc (2 :: H ++ dg (w ++ [pDp]) ++ [0])) t1.
Proof.
  intros HX Hs. rewrite HX, (mcontact_t1_g2 W K Hs). f_equal.
  rewrite enc_pair_app. cbn [pdig app enc dt repeat]. rewrite enc_pair_base in HX.
  change (Tp :: T1 :: W ++ [Tp; T1; T0]) with ((Tp :: T1 :: W) ++ [Tp; T1; T0]).
  rewrite <- HX, <- app_assoc. reflexivity.
Qed.
Lemma iterC_peel k X T Y T' c Z T'' u : roundT X T = Some (Y, T', c) -> iterC (S k) X T = Some (Z, T'', u) ->
  exists u', iterC k Y T' = Some (Z, T'', u') /\ u = c + u'.
Proof.
  intros HR H. cbn [iterC] in H. rewrite HR in H.
  destruct (iterC k Y T') as [[[Z' T3] u']|]; [|discriminate]. inversion H; subst. exists u'. auto.
Qed.
Lemma bodyA_enc D : bodyA (enc D) = true.
Proof.
  induction D as [|d D IH]; [reflexivity|]. cbn [enc]. destruct d as [|k]; cbn [dt].
  - cbn [app bodyA]. exact IH.
  - rewrite <- app_assoc. apply bodyA_rep. exact IH.
Qed.
Lemma sweepE_T0_aux n : forall W, length W <= n -> forall K K', bodyA W = true ->
  sweepE K (W ++ [T0]) = End K' -> exists K0, K' = 2 :: K0.
Proof.
  induction n as [|n IH]; intros W Hlen K K' HB H.
  - destruct W; [|cbn in Hlen; lia]. cbn in H. inversion H; subst. eexists; reflexivity.
  - destruct W as [|x W]; [cbn in H; inversion H; subst; eexists; reflexivity|].
    destruct x.
    + destruct W as [|y W]; [discriminate|].
      assert (HB' : bodyA W = true) by (apply (bodyA_tail y); exact HB).
      destruct y; cbn [sweepE app] in H.
      * destruct W as [|z W]; [discriminate|].
        destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2); [|discriminate]. destruct K as [|s K]; [discriminate|].
        apply (IH (z :: W) ltac:(cbn in Hlen |- *; lia) _ _ HB' H).
      * apply (IH W ltac:(cbn in Hlen; lia) _ _ HB' H).
      * destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2); [|discriminate]. destruct K as [|s K]; [discriminate|].
        apply (IH W ltac:(cbn in Hlen; lia) _ _ HB' H).
    + cbn [sweepE app] in H. apply (IH W ltac:(cbn in Hlen; lia) _ _ HB H).
    + cbn [sweepE app] in H. apply (IH W ltac:(cbn in Hlen; lia) _ _ HB H).
Qed.
Lemma end_top2 D K : sweepE [3] (enc (D ++ [0])) = End K -> exists K0, K = 2 :: K0.
Proof.
  rewrite enc_app. intro H. apply (sweepE_T0_aux (length (enc D)) (enc D) (le_n _) [3] K (bodyA_enc D) H).
Qed.
End lin3c3_train.

Module lin3d18_frame.
Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa.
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
Definition UO (P : nat) (T : tailT) (s : nat) : Z := Ul (FO P T) (enc (phiO P s)) T.
Lemma UO_step P T s : T = tE \/ T = t1 -> 1 <= s <= 2 * Lp P ->
  exists c, (UO P T s = UO P T (s - 1) + Z.of_nat c)%Z /\ (c = 0 \/ c = 4) /\
            roundT (enc (phiO P s)) T = Some (enc (phiO P (s - 1)), T, c).
Proof.
  intros HT Hs. destruct (conjO_c04 P s T HT Hs) as (c & Hc & Hc4). exists c.
  split; [|split; [exact Hc4 | exact Hc]]. unfold UO. rewrite (Ul_round _ _ _ _ _ _ Hc). lia.
Qed.
Lemma UO_zero P T : UO P T 0 = 0%Z.
Proof. unfold UO. exact (Ul_zero (FO P T)). Qed.
Theorem Ul_phiO_mod4 P T s : T = tE \/ T = t1 -> s <= 2 * Lp P -> exists k, UO P T s = (4 * Z.of_nat k)%Z.
Proof.
  intros HT. induction s as [|s IH]; intro Hs.
  - exists 0. rewrite UO_zero. reflexivity.
  - destruct (UO_step P T (S s) HT ltac:(lia)) as (c & E & Hc & _). replace (S s - 1) with s in E by lia.
    destruct (IH ltac:(lia)) as [k Hk]. destruct Hc as [-> | ->]; [exists k | exists (S k)]; rewrite E, Hk; lia.
Qed.
Lemma UO_nonneg P T s : T = tE \/ T = t1 -> s <= 2 * Lp P -> (0 <= UO P T s)%Z.
Proof. intros HT Hs. destruct (Ul_phiO_mod4 P T s HT Hs) as [k ->]. lia. Qed.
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
Import lin3r_round lin3r_count lin3t_round lin3t_count lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame.
Lemma mk1_cells W K g Y : sweepE [3] W = End (2 :: K) -> g <= 3 -> mk1 (Tp :: T1 :: W) g = Some (Y, t1, 4) ->
  rl Y = rl (Tp :: T1 :: W) + g + 7.
Proof.
  intros Hs Hg HM.
  pose proof (proj2 (sweepE_cells_aux (length W) W (le_n _) [3]) _ Hs) as HC. cbn [kc] in HC.
  destruct g as [|[|[|[|g]]]]; [| | | |lia]; cbn [mk1] in HM.
  - apply roundT_cells in HM. rewrite rl_app in HM. cbn [rl rtl tlen tc length] in HM |- *. lia.
  - cbn [mcontact] in HM. rewrite Hs in HM. cbn [mend] in HM. apply omap3_inv in HM as [Hw _].
    pose proof (walk_cells _ _ _ Hw (rep_sPO _ _)) as H. rewrite rl_app, rl_rep in H. cbn [rl rtl kc] in *. lia.
  - cbn [mcontact] in HM. rewrite Hs in HM. destruct K as [|s K]; cbn [mend] in HM; [discriminate|].
    apply omap3_inv in HM as [Hw _].
    assert (HS : sPO [T1]) by (eexists; left; reflexivity).
    pose proof (walk_cells _ _ _ Hw HS) as H. cbn [rl rtl kc] in *. lia.
  - cbn [mcontact] in HM. rewrite Hs in HM. destruct K as [|s K]; cbn [mend] in HM; [discriminate|].
    apply omap3_inv in HM as [Hw _].
    pose proof (walk_cells _ _ _ Hw (rep_sPO _ _)) as H. rewrite rl_app, rl_rep in H. cbn [rl rtl kc] in *. lia.
Qed.
Lemma ndig_phiO P s : ndig (enc (phiO P s)) = mdig (FO P t1).
Proof. rewrite ndig_enc, len_phiO. reflexivity. Qed.
Theorem Ul_contact P X Y g :
  ndig X = mdig (FO P t1) -> QT Y t1 = shiftq (dq1 g) (QT (X ++ [T0; T0]) t1) -> rl Y = rl X + g + 7 ->
  Ul (FO (S P) t1) Y t1 = (4 * Ul (FO P t1) X t1 + beta (FO P t1) + dq1 g - Z.of_nat g - 1)%Z.
Proof.
  intros Hn HQ HR.
  pose proof (kappa_ident_t1 (FO P t1) X ltac:(exists P; right; reflexivity) Hn) as HK. cbn [up] in HK.
  unfold Ul in *. rewrite HQ. unfold shiftq. cbn [fst]. rewrite rl_app in HK. cbn [rl rtl tlen tc length] in *.
  rewrite HR. lia.
Qed.
Definition Vreg (P n s : nat) : Z := (Z.of_nat (n + 4) + Z.of_nat (cellsF (FO P t1) s) + UO P t1 s)%Z.
Definition M1pos (P n s g : nat) : Z := (Z.of_nat (n + 4) + Z.of_nat (cellsF (FO P t1) s) + Z.of_nat g)%Z.
Definition gterm (g : nat) : Z := (3 + 3 * Z.of_nat g + dq1 g)%Z.
Lemma cellsFO P T s : cellsF (FO P T) s = rl (enc (phiO P s)) + tlen T.
Proof. reflexivity. Qed.
Lemma phiO_top P s : exists E, phiO P s = 2 :: E ++ [0].
Proof.
  unfold phiO. destruct (s =? 0); [|destruct (s <=? Lp P)].
  - exists (2 :: dg (blk P (Lp P - 1))). reflexivity.
  - exists (1 :: dg (blk P (s - 1))). reflexivity.
  - exists (0 :: dg (blk P (s - Lp P - 1))). reflexivity.
Qed.
Lemma contact_end P s Y c : roundT (enc (phiO P s)) t1 = Some (Y, t1, c) -> c <> 0 ->
  exists W K, enc (phiO P s) = Tp :: T1 :: W /\ sweepE [3] W = End (2 :: K).
Proof.
  intros HR Hc. destruct (phiO_top P s) as [E HE]. rewrite HE in HR |- *.
  change (enc (2 :: E ++ [0])) with (Tp :: T1 :: enc (E ++ [0])) in HR |- *.
  cbn [roundT] in HR. destruct (sweepE [3] (enc (E ++ [0]))) as [K W' | K |] eqn:Hs.
  - destruct (walk K W'); inversion HR; subst. contradiction.
  - destruct (lin3c3_train.end_top2 E K Hs) as [K0 ->]. exists (enc (E ++ [0])), K0. split; [reflexivity | exact Hs].
  - discriminate.
Qed.
End lin3d18_comp.

Module lin3d18_late.
Import lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d16_comp lin3d18_frame.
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
End lin3d18_late.

Module lin3d18_even.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_late.
Lemma baseZ_up l x : baseZ (4 * l + 1) x = (4 * baseZ l x - 2 - Z.of_nat (dsum (pdig x)))%Z.
Proof. destruct x; cbn [baseZ pdig dsum]; lia. Qed.
Theorem Vz_snoc w y : Vz (w ++ [y]) = (4 * Vz w - 2 * Z.of_nat (length w) - Z.of_nat (dsum (dg w)) + baseZ 1 y)%Z.
Proof.
  induction w as [|x w IH].
  - cbn. lia.
  - cbn [app Vz length dg]. rewrite length_app. cbn [length]. replace (length w + 1) with (S (length w)) by lia.
    rewrite Lp_S_Z, baseZ_up, IH, dsum_app. lia.
Qed.
Lemma Vz_late_snoc P s y : 1 <= s <= Lp P ->
  Vz (blk P (s - 1) ++ [y]) = (4 * Z.of_nat (s - 1) - 2 * Z.of_nat P - Z.of_nat (dsum (dg (blk P (s - 1)))) + baseZ 1 y)%Z.
Proof.
  intro Hs. rewrite Vz_snoc, blk_len, Vz_blk by lia. reflexivity.
Qed.
Lemma U_low P s : 1 <= s <= Lp P ->
  (UO P t1 s = 3 * Z.of_nat s + 1 + Z.of_nat (SW P) - Z.of_nat (dsum (dg (blk P (s - 1)))))%Z.
Proof.
  intro Hs. rewrite UO_formula by lia. rewrite dsum_phiO0. unfold phiO.
  replace (s =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (s <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia).
  cbn [dsum]. rewrite dsum_app. cbn [dsum]. lia.
Qed.
Lemma odd_entry_t1 h w : h <= 1 -> (h = 0 \/ (Z.of_nat (length w) <= Vz w)%Z) ->
  exists s2 u, 1 <= s2 <= 2 * Lp (length w) /\
    iterC (length w) (enc (2 :: h :: dg w ++ [0])) t1 = Some (enc (phiO (length w) s2), t1, u).
Proof.
  intros Hh Hc. destruct (odd_target w h Hh Hc) as [Hcc (s & Hs & _ & Hhw)].
  destruct (iter_odd t1 (or_intror eq_refl) (length w) w h Hcc) as [u Hu].
  assert (HB : phiO (length w) s = 2 :: (h + ccount (length w) w) :: dg (iterw (length w) w) ++ [0])
    by (rewrite phiO_hw, Hhw; reflexivity).
  rewrite <- HB in Hu. exists s, u. auto.
Qed.
Lemma phiO_split P s : 1 <= s <= 2 * Lp P -> exists h w, h <= 1 /\ length w = P /\ phiO P s = 2 :: h :: dg w ++ [0] /\
  ((s <= Lp P /\ h = 1 /\ w = blk P (s - 1)) \/ (Lp P < s /\ h = 0)).
Proof.
  intro Hs. unfold phiO. replace (s =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  destruct (Nat.leb_spec s (Lp P)).
  - exists 1, (blk P (s - 1)). rewrite blk_len. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [lia|]. auto.
  - exists 0, (blk P (s - Lp P - 1)). rewrite blk_len. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
    right. split; [lia | reflexivity].
Qed.
Lemma enc_X00 h w : enc (2 :: h :: dg (w ++ [pC]) ++ [0]) = enc (2 :: h :: dg w ++ [0]) ++ [T0; T0].
Proof.
  rewrite dg_app. cbn [dg pdig]. change [T0; T0] with (enc [0; 0]). rewrite <- enc_app. f_equal. cbn [app].
  f_equal. f_equal. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem even_reentry P s g : 1 <= P -> 1 <= s <= 2 * Lp P -> (g = 0 \/ g = 2) ->
  (Tthr P <= UO P t1 s - Z.of_nat g)%Z ->
  roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
  exists Y N s2 u2, mk1 (enc (phiO P s)) g = Some (Y, t1, 4) /\ s2 <= 2 * Lp (S P) /\
    iterC N Y t1 = Some (enc (phiO (S P) s2), t1, u2).
Proof.
  intros HP Hs Hg HT HR. pose proof (Lp_ge P) as HL.
  destruct (phiO_split P s Hs) as (h & w & Hh & Hw & HX & Hcase).
  destruct (contact_end P s _ _ HR ltac:(lia)) as (W & K & HXW & HsW).
  assert (Hm : forall y, (Z.of_nat (S P) <= Vz (w ++ [y]))%Z \/ h = 0 ->
     exists s2 u, 1 <= s2 <= 2 * Lp (S P) /\
       iterC (S P) (enc (2 :: h :: dg (w ++ [y]) ++ [0])) t1 = Some (enc (phiO (S P) s2), t1, u)).
  { intros y Hy. assert (Hl : length (w ++ [y]) = S P) by (rewrite length_app; cbn; lia).
    destruct (odd_entry_t1 h (w ++ [y]) Hh ltac:(rewrite Hl; destruct Hy; auto)) as (s2 & u & Hs2 & Hu).
    rewrite Hl in Hs2, Hu. exists s2, u. auto. }
  assert (HV : forall y, s <= Lp P -> w = blk P (s - 1) ->
     Vz (w ++ [y]) = (Z.of_nat s - 3 - 3 * Z.of_nat P - e P + UO P t1 s + (baseZ 1 y - 2))%Z).
  { intros y Hl Ew. subst w. rewrite Vz_late_snoc by lia. rewrite U_low by lia. unfold e. lia. }
  assert (HsP : P + 1 <= s).
  { destruct (Nat.le_gt_cases (P + 1) s) as [H|H]; [exact H|]. exfalso.
    pose proof (UO_mono P s P ltac:(lia) ltac:(lia)) as Hm1. rewrite (U_P P HP) in Hm1.
    rewrite Tthr_U in HT. destruct Hg as [Hg|Hg]; rewrite Hg in HT; change (Z.of_nat 0) with 0%Z in HT;
    change (Z.of_nat 2) with 2%Z in HT; lia. }
  destruct Hg as [-> | ->].
  -
    destruct (Hm pC ltac:(destruct Hcase as [(Hl & -> & Ew) | (_ & ->)]; [left; rewrite (HV pC Hl Ew); cbn [baseZ];
        assert (U1 : (UO P t1 (S P) <= UO P t1 s)%Z) by (apply UO_mono; lia);
        rewrite (U_P1 P HP), (U_P P HP) in U1; rewrite Tthr_U in HT;
        destruct (Ul_phiO_mod4 P t1 s (or_intror eq_refl) ltac:(lia)) as [k Hk];
        destruct (Nat.eq_dec s (P + 1)) as [E|E]; [|lia];
        subst s; rewrite Nat2Z.inj_add in *; lia | right; reflexivity]))
      as (s2 & u & Hs2 & Hu).
    rewrite enc_X00, <- HX in Hu.
    cbn [iterC] in Hu. destruct (roundT (enc (phiO P s) ++ [T0; T0]) t1) as [[[Y TY] cY]|] eqn:HRY; [|discriminate].
    destruct (iterC P Y TY) as [[[Z TZ] uZ]|] eqn:HI; [|discriminate]. inversion Hu; subst Z TZ.
    destruct (marker_t1 W K 0 0inf 0 0inf HsW ltac:(lia)) as (Y1 & HM1 & _).
    rewrite <- HXW in HM1. cbn [mk1] in HM1. rewrite HRY in HM1. inversion HM1; subst Y1 TY cY.
    exists Y, P, s2, uZ. split; [cbn [mk1]; exact HRY|]. split; [lia | exact HI].
  -
    destruct (marker_t1 W K 2 0inf 0 0inf HsW ltac:(lia)) as (Y & HM & _).
    rewrite <- HXW in HM. cbn [mk1] in HM.
    pose proof (lin3c3_train.t1_g2_pair [h] w W (2 :: K) ltac:(cbn [app]; rewrite <- HX; exact HXW) HsW) as E2. cbn [app] in E2.
    rewrite <- HX in E2. pose proof HM as HM0. rewrite E2 in HM.
    destruct Hcase as [(Hl & -> & Ew) | (_ & ->)].
    + destruct (Nat.eq_dec s (P + 1)) as [Eb|Eb].
      *
        subst s. replace (P + 1 - 1) with P in Ew by lia. rewrite blk_full in Ew. subst w.
        destruct (climb P []) as [H0 (z' & Ei & Hcr)].
        destruct (iter_odd_ovf t1 (or_intror eq_refl) P (repeat pD P ++ [pDp]) H0 ltac:(rewrite Ei; exact Hcr)) as [u Hu].
        destruct (entry_exact (repeat pD P ++ [pDp]) (S P) ltac:(rewrite length_app, repeat_length; cbn; lia))
          as (rho & Hr & HE & HZ).
        assert (Hlen : length (repeat pD P ++ [pDp]) = S P) by (rewrite length_app, repeat_length; cbn; lia).
        rewrite Hlen in Hr, HE, HZ.
        assert (Hc1 : ccount (S P) (repeat pD P ++ [pDp]) = 1) by (cbn [ccount]; rewrite H0, Ei, Hcr; reflexivity).
        assert (HVz : Vz (repeat pD P ++ [pDp]) = Z.of_nat P).
        { rewrite Vz_snoc, repeat_length. rewrite <- (blk_full P), Vz_blk by lia. rewrite blk_full, dsum_rep_pD.
          cbn [baseZ]. lia. }
        rewrite Hc1, HVz in HZ. assert (Er : rho = Lp (S P) - 1) by lia. subst rho.
        rewrite HE in Hu.
        assert (HB : 2 :: 2 :: dg (blk (S P) (Lp (S P) - 1)) ++ [0] = phiO (S P) 0) by reflexivity.
        rewrite HB in Hu.
        destruct (lin3c3_train.iterC_peel _ _ _ _ _ _ _ _ _ HM Hu) as [u' [Hu' _]].
        exists Y, P, 0, u'. split; [exact HM0|]. split; [lia | exact Hu'].
      * destruct (Hm pDp ltac:(left; rewrite (HV pDp Hl Ew); cbn [baseZ]; rewrite Tthr_U in HT; change (Z.of_nat 2) with 2%Z in HT; lia))
          as (s2 & u & Hs2 & Hu).
        replace (S P) with (S P) in Hu by reflexivity.
        destruct (lin3c3_train.iterC_peel P _ _ _ _ _ _ _ _ HM Hu) as [u' [Hu' _]].
        exists Y, P, s2, u'. split; [exact HM0|]. split; [lia | exact Hu'].
    + destruct (Hm pDp (or_intror eq_refl)) as (s2 & u & Hs2 & Hu).
      destruct (lin3c3_train.iterC_peel P _ _ _ _ _ _ _ _ HM Hu) as [u' [Hu' _]].
      exists Y, P, s2, u'. split; [exact HM0|]. split; [lia | exact Hu'].
Qed.
End lin3d18_even.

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
Lemma dsum_dg_repD k : dsum (dg (repeat pD k)) = k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. rewrite IH. lia. Qed.
Lemma dsum_dg_app w1 w2 : dsum (dg (w1 ++ w2)) = dsum (dg w1) + dsum (dg w2).
Proof. induction w1 as [|x w IH]; [reflexivity|]. cbn [app dg]. rewrite !dsum_app, IH. lia. Qed.
Lemma Lp3 n : Lp (n + 3) = 64 * Lp n + 21.
Proof. replace (n + 3) with (S (S (S n))) by lia. cbn [Lp]. lia. Qed.
Theorem SW_pk n : 1 <= n -> SW (46 * Lp n + 13) = 46 * Lp n + 12.
Proof.
  intro Hn. pose proof (Lp_ge4 n) as H4.
  set (j := 46 * Lp n + 10 - n).
  replace (46 * Lp n + 13) with (j + (n + 3)) by (unfold j; lia).
  rewrite (SW_arun j (n + 3)) by (rewrite Lp3; unfold j; lia).
  rewrite Lp3. replace (64 * Lp n + 21 - (1 + j)) with (18 * Lp n + n + 10) by (unfold j; lia).
  rewrite blk_pk by exact Hn. rewrite !dsum_dg_app, dsum_dg_repD. cbn [dg pdig app dsum]. unfold j. lia.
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
Theorem level1 : muk O = 29 /\ dk O = 48 /\ eAk O = -55 /\ eBk O = 8 /\ z0k O = -268 /\ z1k O = 836 /\
                 ok_ O = 69 /\ ck O = 828 /\ Tthr (pk O) = 42.
Proof.
  assert (E : e 13 = 1) by exact e_p1.
  pose proof (S_closed 13) as HS. pose proof (F_closed 13) as HF.
  change (Z.of_nat (2 * 13 + 3)) with 29 in HS, HF. rewrite E in HS, HF.
  assert (Hd : dk O = 48) by reflexivity.
  assert (HA : eAk O = -55) by (unfold eAk; change (pk O) with 13%nat; rewrite Hd; lia).
  assert (HB : eBk O = 8) by (unfold eBk; rewrite HA; change (pk O) with 13%nat; rewrite Hd; lia).
  assert (HT : Tthr (pk O) = 42) by (unfold Tthr; change (pk O) with 13%nat; rewrite E; reflexivity).
  unfold ck, ok_, z1k, z0k, zm2. rewrite HA, HB, Hd, HT. repeat split; reflexivity.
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
Theorem regimes n :
  eAk n <= - Tthr (pk n) /\ Z.odd (eAk n) = true /\ - Tthr (pk n) < eBk n /\ Z.even (eBk n) = true.
Proof.
  destruct n as [|n].
  - destruct level1 as (_ & _ & HA & HB & _ & _ & _ & _ & HT). rewrite HA, HB, HT. repeat split; reflexivity || lia.
  - pose proof (level_closed n) as H. cbn zeta in H. destruct H as (_ & _ & HT & HA & HB & _).
    rewrite HT, HA, HB. pose proof (Lp_pos n). set (a := Z.of_nat (Lp n)).
    repeat split; try lia.
    + replace (-53 - 178 * a) with (1 + 2 * (- 27 - 89 * a)) by lia. rewrite Z.odd_add_mul_2. reflexivity.
    + replace (10 - 58 * a) with (2 * (5 - 29 * a)) by lia. apply Z.even_mul.
Qed.
End lin3d16_seeds.

Module lin3d18_lock.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_seeds lin3d18_frame lin3d18_comp.
Lemma Vreg_jump P n s0 s : s <= s0 -> s0 <= 2 * Lp P -> Vreg P (3 * (s0 - s) + n) s = Vreg P n s0.
Proof.
  intros H1 H2. unfold Vreg, UO.
  assert (HF : famOK (FO P t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO P t1) s0 HF ltac:(cbn [maxS]; lia)) as U0. pose proof (Ul_phi (FO P t1) s HF ltac:(cbn [maxS]; lia)) as U1.
  unfold encF in U0, U1. cbn [phiF fst snd] in U0, U1. rewrite U0, U1.
  pose proof (usedF_eq (FO P t1) s0 s0 HF ltac:(cbn [maxS]; lia) (le_n _)) as E0.
  pose proof (usedF_eq (FO P t1) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as E1.
  replace (s0 - s0) with 0 in E0 by lia. replace (s - s) with 0 in E1 by lia. lia.
Qed.
Lemma usedF_UO P s0 k : k <= s0 -> s0 <= 2 * Lp P ->
  Z.of_nat (usedF (FO P t1) s0 k) = (UO P t1 s0 - UO P t1 (s0 - k))%Z.
Proof.
  intros Hk Hs. unfold UO. assert (HF : famOK (FO P t1)) by (right; reflexivity).
  pose proof (phiF_iterC (FO P t1) s0 k HF ltac:(cbn [maxS]; lia) Hk) as HI.
  pose proof (Ul_iterC (FO P t1) _ _ _ _ _ _ HI) as HU. unfold encF in HU. cbn [phiF fst snd] in HU. lia.
Qed.
Lemma jump_then P s0 s l0 n g rr c' : s <= s0 -> s0 <= 2 * Lp P ->
  cfgR l0 (3 * (s0 - s) + n) (enc (phiO P s)) (tc t1 *> [S0]^^g *> rr) -[tm]->+ c' ->
  cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^(usedF (FO P t1) s0 (s0 - s) + g) *> rr) -[tm]->+ c'.
Proof.
  intros H1 H2 H. assert (HF : famOK (FO P t1)) by (right; reflexivity).
  destruct (phi_jump (FO P t1) s0 (s0 - s) g l0 n rr HF ltac:(cbn [maxS]; lia) ltac:(lia)) as [t [_ Ht]].
  replace (s0 - (s0 - s)) with s in Ht by lia. cbn [phiF fst snd] in Ht.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Ht)|]. exact H.
Qed.
Lemma Lp_odd n : exists j, Lp n = 2 * j + 1.
Proof. destruct n as [|n]; [exists 0; reflexivity|]. exists (2 * Lp n). cbn [Lp]. lia. Qed.
Theorem eA_mod4 n : Z.modulo (eAk n) 4 = 1%Z.
Proof.
  destruct n as [|n].
  - destruct level1 as (_ & _ & HA & _). rewrite HA. reflexivity.
  - pose proof (level_closed n) as H. cbn zeta in H. destruct H as (_ & _ & _ & HA & _). rewrite HA.
    pose proof (Lp_odd n) as [j Hj]. rewrite Hj, Nat2Z.inj_add, Nat2Z.inj_mul.
    replace (-53 - 178 * (Z.of_nat 2 * Z.of_nat j + Z.of_nat 1))%Z with (1 + 4 * (-58 - 89 * Z.of_nat j))%Z by lia.
    rewrite Z.mul_comm, Z.mod_add by lia. reflexivity.
Qed.
End lin3d18_lock.

Module lin3d25_comp.
Import lin3r_rules lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_even
 lin3d18_lock.
Definition Uout (P : nat) : Z := UO P t1 (2 * Lp P - 2).
Definition muZ (P : nat) : Z := Z.of_nat (2 * P + 3).
Definition cA (P : nat) : Z := (delta P - beta (FO P t1))%Z.
Definition Hblank (P : nat) (e : Z) (g h : nat) : Z :=
  (-4 * e + beta (FO P t1) + gterm g + (2 ^ muZ P - delta P - Uout P) + Z.of_nat h)%Z.
Definition nextm (P : nat) (e : Z) (g : nat) (H : Z) : Z := (4 * e + (H - 2 ^ muZ P) + cA P - gterm g)%Z.
Lemma nextm_Hblank P e g h : nextm P e g (Hblank P e g h) = (Z.of_nat h - Uout P)%Z.
Proof. unfold nextm, Hblank, cA. lia. Qed.
Theorem comp_law_exact P s g l0 n Y N s2 u2 h r : 1 <= P ->
  1 <= s <= 2 * Lp P -> g <= 3 ->
  roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
  mk1 (enc (phiO P s)) g = Some (Y, t1, 4) ->
  iterC N Y t1 = Some (enc (phiO (S P) s2), t1, u2) -> s2 <= 2 * Lp (S P) ->
  exists H, Z.of_nat H = Hblank P (Z.of_nat g - UO P t1 s) g h /\
    cfgR l0 n (enc (phiO P s)) (tc t1 *> [S0]^^g *> mk6 *> [S0]^^H *> r)
      -[tm]->+
    cfgR (lin3s_shed.shed_base l0 (3 + (3 * s2 + (3 * N + (3 + n))))) 2 (enc (phiO P (2 * Lp P - 2)))
         (tc t1 *> [S0]^^h *> r) /\
    (Z.of_nat ((3 * s2 + (3 * N + (3 + n))) + 7) - Vreg P n s
       = -3 * (M1pos P n s g - Vreg P n s) + Fc P + gterm g)%Z.
Proof.
  intros HP Hs Hg HR HM HI Hs2.
  destruct (contact_end P s _ _ HR ltac:(lia)) as (W & K & HX & HsW).
  destruct P as [|p]; [lia|].
  destruct (shed_margin (S p) t1 h l0 (3 * s2 + (3 * N + (3 + n))) r (or_intror eq_refl) ltac:(lia)) as (c & Hsh & Hc).
  set (H := 4 + (u2 + (usedF (FO (S (S p)) t1) s2 s2 + (c + h)))).
  pose proof (mk1_cells W K g Y HsW Hg ltac:(rewrite <- HX; exact HM)) as HC. rewrite <- HX in HC.
  destruct (marker_t1 W K g l0 n r HsW Hg) as (Y' & HM' & _ & HQ & _).
  rewrite <- HX in HM', HQ. rewrite HM in HM'. inversion HM'; subst Y'. clear HM'.
  pose proof (Ul_contact (S p) (enc (phiO (S p) s)) Y g (ndig_phiO (S p) s) HQ HC) as HU.
  pose proof (Ul_iterC (FO (S (S p)) t1) _ _ _ _ _ _ HI) as HU2.
  pose proof (iterC_cells _ _ _ _ _ _ HI) as HC2.
  assert (HF : famOK (FO (S (S p)) t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO (S (S p)) t1) s2 HF ltac:(cbn [maxS]; lia)) as HU3. unfold encF in HU3. cbn [phiF fst snd] in HU3.
  pose proof (usedF_eq (FO (S (S p)) t1) s2 s2 HF ltac:(cbn [maxS]; lia) (le_n _)) as HE.
  replace (s2 - s2) with 0 in HE by lia.
  exists H. split.
  - unfold H, Hblank, Uout, muZ, UO. unfold UO in Hc.
    replace (Z.of_nat (2 * S p + 3)) with (Z.of_nat (2 * S p + 3)) in Hc by reflexivity.
    unfold gterm. rewrite !Nat2Z.inj_add. lia.
  - split.
    + destruct (marker_t1 W K g l0 n ([S0]^^(u2 + (usedF (FO (S (S p)) t1) s2 s2 + (c + h))) *> r) HsW Hg)
        as (Y' & HM' & Hst & _).
      rewrite <- HX in HM', Hst. rewrite HM in HM'. inversion HM'; subst Y'. clear HM'.
      unfold H. rewrite (zeros_split 4). eapply progress_evstep_trans; [exact Hst|].
      destruct (iterC_steps _ _ _ _ _ _ l0 (3 + n) (usedF (FO (S (S p)) t1) s2 s2 + (c + h)) r HI) as [t1' [_ Ht1]].
      eapply evstep_trans; [apply (without_counter _ _ _ _ Ht1)|].
      destruct (phi_jump (FO (S (S p)) t1) s2 s2 (c + h) l0 (3 * N + (3 + n)) r HF ltac:(cbn [maxS]; lia) (le_n _))
        as [t2 [_ Ht2]].
      replace (s2 - s2) with 0 in Ht2 by lia. cbn [phiF fst snd] in Ht2.
      eapply evstep_trans; [apply (without_counter _ _ _ _ Ht2)|].
      apply progress_evstep. exact Hsh.
    + unfold Vreg, M1pos, gterm, Fc, UO. rewrite !cellsFO in *. cbn [tlen tc length] in *.
      lia.
Qed.
Theorem comp_exact_even P s0 (e : Z) l0 n h r : 1 <= P -> s0 <= 2 * Lp P -> (0 <= UO P t1 s0 + e)%Z ->
  (e <= - Tthr P)%Z -> Z.even e = true ->
  exists G H m, Z.of_nat G = (UO P t1 s0 + e)%Z /\ Z.of_nat H = Hblank P e 0 h /\
    cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (lin3s_shed.shed_base l0 m) 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^h *> r) /\
    (Z.of_nat (m + 4) - Vreg P n s0 = -3 * e + Fc P)%Z.
Proof.
  intros HP Hs0 HG Hc Hev.
  assert (Hneg : (e < 0)%Z) by (unfold Tthr, lin3d14_kappa.e in Hc; lia).
  destruct (first_contact P t1 s0 e (or_intror eq_refl) Hs0 Hneg HG) as (s & Hs & Hg & HU1 & HR).
  set (g := Z.to_nat (UO P t1 s + e)).
  assert (Hgz : Z.of_nat g = (UO P t1 s + e)%Z) by (unfold g; rewrite Z2Nat.id; lia).
  assert (Hused : Z.of_nat (usedF (FO P t1) s0 (s0 - s)) = (UO P t1 s0 - UO P t1 s)%Z)
    by (rewrite usedF_UO by lia; replace (s0 - (s0 - s)) with s by lia; reflexivity).
  assert (HV := Vreg_jump P n s0 s ltac:(lia) Hs0).
  destruct (Ul_phiO_mod4 P t1 s (or_intror eq_refl) ltac:(lia)) as [k Hk].
  assert (Hg02 : g = 0 \/ g = 2).
  { apply Z.even_spec in Hev. destruct Hev as [j Hj]. unfold UO in Hgz. lia. }
  destruct (even_reentry P s g HP ltac:(lia) Hg02 ltac:(lia) HR) as (Y & N & s2 & u2 & HM & Hs2 & HI).
  destruct (comp_law_exact P s g l0 (3 * (s0 - s) + n) Y N s2 u2 h r HP ltac:(lia) ltac:(lia) HR HM HI Hs2)
    as (H & HH & Hrun & Hpos).
  set (m := 3 + (3 * s2 + (3 * N + (3 + (3 * (s0 - s) + n))))).
  exists (usedF (FO P t1) s0 (s0 - s) + g), H, m.
  split; [rewrite Nat2Z.inj_add, Hused, Hgz; lia|].
  split.
  { rewrite HH. replace (Z.of_nat g - UO P t1 s)%Z with e by lia. unfold Hblank.
    assert (gterm g = gterm 0) by (destruct Hg02 as [-> | ->]; reflexivity). lia. }
  split; [apply jump_then; [lia | lia | exact Hrun]|].
  unfold m. rewrite <- HV.
  replace (Z.of_nat (3 + (3 * s2 + (3 * N + (3 + (3 * (s0 - s) + n)))) + 4))
    with (Z.of_nat (3 * s2 + (3 * N + (3 + (3 * (s0 - s) + n))) + 7)) by lia.
  rewrite Hpos. unfold M1pos, Vreg. assert (gterm g = 0%Z) by (destruct Hg02 as [-> | ->]; reflexivity).
  unfold Vreg, M1pos in *. lia.
Qed.
End lin3d25_comp.

Module lin3d25_train.
Import lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_comp lin3d25_comp.
Fixpoint trainR (Hs : list nat) (r : side) : side :=
  match Hs with [] => r | H :: Hs' => mk6 *> [S0]^^H *> trainR Hs' r end.
Definition stepm (P : nat) (e : Z) (H : nat) : Z := nextm P e 0 (Z.of_nat H).
Lemma stepm_eq P e H : stepm P e H = (4 * e + (Z.of_nat H - 2 ^ muZ P) + cA P)%Z.
Proof. unfold stepm, nextm. change (gterm 0) with 0%Z. lia. Qed.
Fixpoint TrainOK (P : nat) (e : Z) (Hs : list nat) : Prop :=
  match Hs with
  | [] => True
  | H :: Hs' => (e <= - Tthr P)%Z /\ Z.even e = true /\ (0 <= stepm P e H + Uout P)%Z /\ TrainOK P (stepm P e H) Hs'
  end.
Definition Kturn (P : nat) : Z := (2 ^ muZ P - delta P)%Z.
End lin3d25_train.

Module lin3d26_debris.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d25_comp.
Lemma Ul_top p : 1 <= p -> (UO p t1 (2 * Lp p - 1) = 2 ^ muZ p - delta p)%Z.
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as Hl. unfold UO, muZ.
  pose proof (Ul_phi (FO p t1) (2 * Lp p - 1) ltac:(cbn; right; reflexivity) ltac:(cbn [maxS]; lia)) as H1.
  unfold encF, phiF in H1. cbn [fst snd] in H1. rewrite H1.
  pose proof (usedF_eq (FO p t1) (2 * Lp p - 1) (2 * Lp p - 1) ltac:(cbn; right; reflexivity) ltac:(cbn [maxS]; lia) (le_n _)) as E.
  replace (2 * Lp p - 1 - (2 * Lp p - 1)) with 0 in E by lia.
  rewrite !cellsF_dsum in E. cbn [phiF fst snd] in E. rewrite !len_phiO, dsum_phiO0 in E.
  assert (Hd : dsum (phiO p (2 * Lp p - 1)) + 1 = 2 + SW (S p)).
  { unfold phiO. replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - (1 + 1)) by lia.
    change (SW (S p)) with (SW (1 + p)). rewrite (SW_arun 1 p) by lia. cbn [dsum]. rewrite dsum_app. cbn [dsum]. lia. }
  pose proof (Lp_Z p) as L. rewrite pow4_pow2 in L.
  replace (2 * Z.of_nat (S p))%Z with (Z.of_nat (2 * p + 3) - 1)%Z in L by lia.
  replace (2 ^ Z.of_nat (2 * p + 3))%Z with (2 * 2 ^ (Z.of_nat (2 * p + 3) - 1))%Z
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  unfold delta. lia.
Qed.
Theorem shed_len p : 1 <= p ->
  (2 ^ muZ p - delta p - Uout p + Z.of_nat (cellsF (FO (S p) t1) 0) = 12 + Z.of_nat (cellsF (FO p t1) (2 * Lp p - 2)))%Z.
Proof.
  intro Hp. destruct (shed_out_split p) as (Y & HY1 & HY2). pose proof (Lp_ge5 p Hp) as Hl.
  destruct (conjO p (2 * Lp p - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1.
  pose proof (roundT_cells _ _ _ _ _ (shedO (S p) t1)) as C2.
  pose proof (Ul_round (FO p t1) _ _ _ _ _ Hc) as U1.
  pose proof (Ul_top p Hp) as U2. unfold UO in U2.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold Uout, UO. rewrite !cellsFO. lia.
Qed.
Theorem kap_eq P : 1 <= P -> (Vreg P 2 (2 * Lp P - 2) + Fc P - 3 - 2 ^ muZ P = - cA P)%Z.
Proof.
  intro HP. pose proof (shed_len P HP) as E. unfold Vreg, Fc, cA. fold (Uout P). unfold Uout in *. lia.
Qed.
Lemma ls_app' l A B : ls l (A ++ B) = ls (ls l B) A.
Proof. induction A as [|t A IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Lemma shed_base_ls l m : lin3s_shed.shed_base l m = ls l [2; 3 + m].
Proof. unfold lin3s_shed.shed_base. cbn [ls]. cbn [lpow]. reflexivity. Qed.
Fixpoint dstk (Ms : list nat) : list nat := match Ms with [] => [] | m :: Ms' => dstk Ms' ++ [2; 3 + m] end.
Lemma dstk_ge2 Ms : Forall (le 2) (dstk Ms).
Proof.
  induction Ms as [|m Ms IH]; cbn [dstk]; [constructor|].
  apply Forall_app. split; [exact IH|]. constructor; [lia|constructor; [lia|constructor]].
Qed.
End lin3d26_debris.

Module lin3d25_window.
Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_comp lin3d18_frame lin3d25_comp.
Local Open Scope Z_scope.
Definition SWN (p : nat) : nat := dsum (dg (blkFast p (LpN p - 1))).
Lemma SWN_eq p : SWN p = SW p.
Proof.
  unfold SWN, SW. rewrite blkFast_eq. replace (LpN p - 1)%N with (N.of_nat (Lp p - 1)).
  - rewrite blkN_eq. reflexivity.
  - rewrite LpN_eq. pose proof (Lp_pos p). lia.
Qed.
Definition TN (P : nat) : Z := 3 * Z.of_nat P + 2 + (Z.of_nat (SWN P) - Z.of_nat P).
Lemma TN_eq P : TN P = Tthr P.
Proof. unfold TN, Tthr, e. rewrite SWN_eq. reflexivity. Qed.
Definition dN (p : nat) : Z := 2 + Z.of_nat (SWN (S p)) - Z.of_nat (SWN p).
Lemma dN_eq p : dN p = delta p.
Proof. unfold dN, delta. rewrite !SWN_eq. reflexivity. Qed.
Definition UoN (P : nat) : Z := Z.of_N (usedFN (FO P t1) (2 * LpN P - 2) (2 * LpN P - 2)).
Lemma UoN_eq P : UoN P = Uout P.
Proof.
  unfold UoN, Uout, UO. pose proof (Lp_pos P) as HL.
  assert (HF : famOK (FO P t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO P t1) (2 * Lp P - 2) HF ltac:(cbn [maxS]; lia)) as HU. unfold encF in HU. cbn [phiF fst snd] in HU.
  rewrite HU. replace (2 * LpN P - 2)%N with (N.of_nat (2 * Lp P - 2)) by (rewrite LpN_eq; lia).
  rewrite usedFN_eq. lia.
Qed.
End lin3d25_window.

Module lin3d28_aend.
Import lin3t_round lin3k_phi lin3b1_jump lin3d18_frame lin3d28_dd.
Definition DDOK (Pt : nat) (e : Z) (Pb rho k u : nat) : Prop :=
  forall s, 1 <= s <= 2 * Lp Pt -> (0 <= UO Pt t1 s + e < 4)%Z ->
    roundT (enc (phiO Pt s)) t1 = Some (enc (phiO Pt (s - 1)), t1, 4) ->
    exists Y, ddcontact (enc (phiO Pt s)) = Some Y /\ iterC k Y tE = Some (enc (phiE Pb rho), tE, u).
Lemma ovfE4 P T : T = tE \/ T = t1 ->
  exists c, c <= 4 /\ roundT (enc (phiE P 0)) T = Some (enc (3 :: dg (blk P (Lp P - 1)) ++ [0]), T, c).
Proof.
  intros HT. destruct (rnd_blk P 0 (Lp_pos P)) as [e He].
  pose proof (bridge [] (blk P 0) T (Forall_nil _) HT) as HB. rewrite He in HB. cbn [app] in HB.
  exists (if e then 4 else 0). split; [destruct e; lia|]. unfold phiE. exact HB.
Qed.
End lin3d28_aend.

Module lin3d28_climb.
Import lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame.
Definition CanonC (P : nat) (e : Z) : Prop :=
  forall s, 1 <= s <= 2 * Lp P -> (0 <= UO P t1 s + e < 4)%Z ->
    roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
    exists s2, s2 <= 2 * Lp (S P) /\
      mk1 (enc (phiO P s)) (Z.to_nat (UO P t1 s + e)) = Some (enc (phiO (S P) s2), t1, 4).
Definition cstep (P : nat) (e : Z) (H : nat) : Z := (4 * e + Z.of_nat H - beta (FO P t1))%Z.
Fixpoint ClimbOK (P : nat) (e : Z) (Hs : list nat) : Prop :=
  match Hs with
  | [] => True
  | H :: Hs' => (e < 0)%Z /\ Z.even e = true /\ CanonC P e /\ 4 <= H /\ ClimbOK (S P) (cstep P e H) Hs'
  end.
Fixpoint clast (P : nat) (e : Z) (Hs : list nat) : Z :=
  match Hs with [] => e | H :: Hs' => clast (S P) (cstep P e H) Hs' end.
End lin3d28_climb.
