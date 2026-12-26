From L3 Require lin3c3_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_late.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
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
