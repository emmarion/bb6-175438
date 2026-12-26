From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3d9_t1 lin3w_episodes.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_lock lin3d20_noexit lin3d25_comp lin3d25_train lin3d26_debris lin3d44_partial lin3d27_death lin3d28_dd lin3d24_leftend lin3d38_level0 lin3m1_shed lin3e23_body.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Theorem child_die p s (y : Z) G K1 n R : 1 <= p -> s <= 2 * Lp (S p) -> Forall (le 2) K1 ->
  Z.of_nat G = (UO (S p) t1 s + y)%Z -> (0 <= Uout p + y - Kturn p)%Z -> (Kd p <= y - Kturn p)%Z ->
  cfgR (ls 0inf (K1 ++ KA)) n (enc (phiO (S p) s)) (tc t1 *> [S0]^^G *> R) -[tm]->+
  Barr0 (retS K1 ([S0]^^(S (mS s n)) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(Z.to_nat (y - Kturn p - Kd p)) *> R))).
Proof.
  intros Hp Hs HK HG Hh HKd.
  set (h := Z.to_nat (Uout p + y - Kturn p)).
  pose proof (shed_x p s y G h (ls 0inf (K1 ++ KA)) n R Hp Hs HG ltac:(unfold h; lia)) as W1.
  pose proof (death_walk p 0inf [] (K1 ++ KA) [mS s n] 2 h R Hp (Forall_nil _) ltac:(unfold h; lia)) as W2.
  cbn [app] in W2.
  assert (EW : wlist [mS s n] p 2 = mS s n :: Mdeath p 2) by reflexivity.
  rewrite EW in W2. cbn [hd tl lin3w_episodes.fw] in W2.
  rewrite (rs_tl0_rep 6) in W2. change lin3d27_death.Ddeath with Dd in W2. rewrite death_tail in W2.
  replace (Z.to_nat (Z.of_nat h - Uout p - Kd p)) with (Z.to_nat (y - Kturn p - Kd p)) in W2 by (unfold h; lia).
  set (Y := trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(Z.to_nat (y - Kturn p - Kd p)) *> R)) in *.
  pose proof (ret_run K1 (repeat Tp (S (mS s n))) ([S0] *> Y) HK eq_refl) as W3. rewrite rs_tl0_rep in W3.
  assert (E0 : [S0]^^(mS s n) *> [S0] *> Y = [S0]^^(S (mS s n)) *> Y).
  { change ([S0] *> Y) with (S0 >> Y). rewrite lin3w_episodes.zeros_snoc'. reflexivity. }
  rewrite E0 in W3.
  eapply progress_trans; [exact W1|].
  eapply progress_trans; [exact W2|].
  exact W3.
Qed.
Theorem child_comp1 P (e : Z) s0 n s G H h l0 r : 2 <= P -> s0 <= 2 * Lp P -> (e <= - Tthr P)%Z -> (e mod 4 = 1)%Z ->
  1 <= s <= 2 * Lp P -> UO P t1 s = (1 - e)%Z -> UO P t1 (s - 1) = (- 3 - e)%Z -> lin3d20_noexit.C1at (phiO P (s - 1)) ->
  Z.of_nat G = (UO P t1 s0 + e)%Z -> Z.of_nat H = Hblank P e 1 h ->
  exists m, (Z.of_nat (m + 4) = Vreg P n s0 - 3 * e + Fc P + 24)%Z /\
    cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (ls l0 [2; 3 + m]) 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros HP Hs0 Hc Hm4 Hs HU1 HU0 HC1 HG HH.
  assert (Hneg : (e < 0)%Z) by (unfold Tthr, lin3d14_kappa.e in Hc; lia).
  destruct (first_contact P t1 s0 e (or_intror eq_refl) Hs0 Hneg ltac:(lia)) as (s' & Hs' & Hg & HU1' & HR).
  destruct (Ul_phiO_mod4 P t1 s' (or_intror eq_refl) ltac:(lia)) as [k Hk].
  assert (HUs' : UO P t1 s' = (1 - e)%Z).
  { assert (E4 : ((UO P t1 s' + e) mod 4 = 1)%Z).
    { rewrite Hk. rewrite Z.add_comm, <- Z.add_mod_idemp_r by lia.
      replace (4 * Z.of_nat k mod 4)%Z with 0%Z by (rewrite Z.mul_comm, Z.mod_mul by lia; reflexivity).
      rewrite Z.add_0_r. exact Hm4. }
    assert (E1 : (UO P t1 s' + e = 1)%Z).
    { rewrite Z.mod_small in E4 by lia. exact E4. }
    lia. }
  assert (Es : s' = s).
  { apply (contact_unique P s' s (1 - e)); try lia. }
  subst s'.
  assert (HT : (Tthr P + 1 <= UO P t1 s)%Z) by lia.
  assert (Hused : Z.of_nat (usedF (FO P t1) s0 (s0 - s)) = (UO P t1 s0 - UO P t1 s)%Z)
    by (rewrite usedF_UO by lia; replace (s0 - (s0 - s)) with s by lia; reflexivity).
  destruct (gap1_C1_reentry P s HP ltac:(lia) HT HR HC1) as (E & a & N & s2 & u & Ha & HE & _ & Hs2 & HI).
  pose proof (lin3d9_t1.t1_g1_out (enc (phiO P s)) _ E a HR ltac:(rewrite HE; reflexivity) Ha) as HM.
  destruct (comp_law_exact P s 1 l0 (3 * (s0 - s) + n) _ N s2 u h r ltac:(lia) ltac:(lia) ltac:(lia) HR
              ltac:(exact HM) HI ltac:(lia)) as (H' & HH' & Hrun & Hlaw).
  assert (HV := Vreg_jump P n s0 s ltac:(lia) Hs0).
  exists (3 + (3 * s2 + (3 * N + (3 + (3 * (s0 - s) + n))))).
  split.
  { assert (Hd : (M1pos P (3 * (s0 - s) + n) s 1 - Vreg P (3 * (s0 - s) + n) s = 1 - UO P t1 s)%Z)
      by (unfold M1pos, Vreg; lia).
    rewrite Hd, HV in Hlaw. change (gterm 1) with 24%Z in Hlaw.
    revert Hlaw HU1. generalize (Vreg P n s0) (Fc P) (UO P t1 s). intros V F U Hlaw HU. lia. }
  assert (EG : G = usedF (FO P t1) s0 (s0 - s) + 1) by lia. subst G.
  assert (EH : H' = H) by (rewrite HU1 in HH'; replace (Z.of_nat 1 - (1 - e))%Z with e in HH' by lia; lia).
  subst H'.
  rewrite <- shed_base_ls. apply jump_then; [lia | lia | exact Hrun].
Qed.
