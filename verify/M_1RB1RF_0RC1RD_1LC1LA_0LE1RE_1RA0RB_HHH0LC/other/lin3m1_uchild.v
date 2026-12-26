From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame lin3d18_comp lin3d18_lock lin3d25_train lin3d28_climb lin3d28_dd lin3d28_aend.
From Coq Require Import List Arith Lia ZArith NArith.
Import ListNotations.
Local Open Scope nat_scope.
Theorem climb_canon_u P s0 (e : Z) : 1 <= P -> s0 <= 2 * Lp P -> (0 <= UO P t1 s0 + e)%Z ->
  (e < 0)%Z -> Z.even e = true -> CanonC P e ->
  exists G s2 k, Z.of_nat G = (UO P t1 s0 + e)%Z /\ s2 <= 2 * Lp (S P) /\
    (UO (S P) t1 s2 = - 4 * e + beta (FO P t1) - 4)%Z /\
    forall l0 n G' r, cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^(4 + G') *> r) -[tm]->+
                      cfgR l0 (k + n) (enc (phiO (S P) s2)) (tc t1 *> [S0]^^G' *> r).
Proof.
  intros HP Hs0 HG Hneg Hev HC.
  destruct (first_contact P t1 s0 e (or_intror eq_refl) Hs0 Hneg HG) as (s & Hs & Hg & HU1 & HR).
  set (g := Z.to_nat (UO P t1 s + e)).
  assert (Hgz : Z.of_nat g = (UO P t1 s + e)%Z) by (unfold g; rewrite Z2Nat.id; lia).
  assert (Hused : Z.of_nat (usedF (FO P t1) s0 (s0 - s)) = (UO P t1 s0 - UO P t1 s)%Z)
    by (rewrite usedF_UO by lia; replace (s0 - (s0 - s)) with s by lia; reflexivity).
  destruct (Ul_phiO_mod4 P t1 s (or_intror eq_refl) ltac:(lia)) as [k Hk].
  assert (Hg02 : g = 0 \/ g = 2).
  { apply Z.even_spec in Hev. destruct Hev as [j Hj]. unfold UO in Hgz. lia. }
  destruct (HC s ltac:(lia) ltac:(lia) HR) as (s2 & Hs2 & HM). fold g in HM.
  destruct (contact_end P s _ _ HR ltac:(lia)) as (W & K & HX & HsW).
  rewrite HX in HM.
  pose proof (mk1_cells W K g _ HsW ltac:(lia) HM) as HCl. rewrite <- HX in HCl.
  destruct (marker_t1 W K g 0inf 0 0inf HsW ltac:(lia)) as (Y' & HM' & _ & HQ & _).
  rewrite HM in HM'. inversion HM'; subst Y'. clear HM'. rewrite <- HX in HQ.
  pose proof (Ul_contact P (enc (phiO P s)) _ g (ndig_phiO P s) HQ HCl) as HUc.
  exists (usedF (FO P t1) s0 (s0 - s) + g), s2, (3 + 3 * (s0 - s)).
  split; [rewrite Nat2Z.inj_add, Hused, Hgz; lia|].
  split; [exact Hs2|].
  split.
  - unfold UO at 1. rewrite HUc. fold (UO P t1 s).
    replace (UO P t1 s) with (Z.of_nat g - e)%Z by lia.
    destruct Hg02 as [-> | ->]; cbn [dq1]; lia.
  - intros l0 n G' r. apply jump_then; [lia | lia |].
    destruct (marker_t1 W K g l0 (3 * (s0 - s) + n) ([S0]^^G' *> r) HsW ltac:(lia)) as (Y' & HM' & Hst & _).
    rewrite HM in HM'. inversion HM'; subst Y'. clear HM'. rewrite <- HX in Hst.
    replace (3 + 3 * (s0 - s) + n) with (3 + (3 * (s0 - s) + n)) by lia.
    rewrite (zeros_split 4). exact Hst.
Qed.
Theorem climb_casc_u Hs : forall P s0 (e : Z), 1 <= P -> s0 <= 2 * Lp P -> (0 <= UO P t1 s0 + e)%Z ->
  ClimbOK P e Hs ->
  exists s1 k G1, s1 <= 2 * Lp (length Hs + P) /\
    Z.of_nat G1 = (UO (length Hs + P) t1 s1 + clast P e Hs)%Z /\
    forall l0 n G r, Z.of_nat G = (UO P t1 s0 + e)%Z ->
      cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> trainR Hs r) -[tm]->*
      cfgR l0 (k + n) (enc (phiO (length Hs + P) s1)) (tc t1 *> [S0]^^G1 *> r).
Proof.
  induction Hs as [|H Hs IH]; intros P s0 e HP Hs0 HG HOK.
  - set (G := Z.to_nat (UO P t1 s0 + e)).
    exists s0, 0, G. cbn [length Nat.add clast]. split; [exact Hs0|]. split; [unfold G; lia|].
    intros l0 n G' r HG'. assert (E : G' = G) by (unfold G; lia). subst G'. apply evstep_refl.
  - destruct HOK as (Hneg & Hev & HC & HH & HOK).
    destruct (climb_canon_u P s0 e HP Hs0 HG Hneg Hev HC) as (G0 & s2 & k0 & HG0 & Hs2 & HU & Hrun).
    destruct (IH (S P) s2 (cstep P e H) ltac:(lia) Hs2 ltac:(unfold cstep; rewrite HU; lia) HOK)
      as (s1 & k1 & G1 & Hs1 & HG1 & Hrun2).
    replace (length Hs + S P) with (length (H :: Hs) + P) in * by (cbn; lia).
    exists s1, (k1 + k0), G1. split; [exact Hs1|]. split; [exact HG1|].
    intros l0 n G r HG'. assert (EG : G = G0) by lia. subst G.
    cbn [trainR]. replace H with (4 + (H - 4)) at 1 by lia.
    eapply evstep_trans; [apply progress_evstep; apply Hrun|].
    replace (k1 + k0 + n) with (k1 + (k0 + n)) by lia.
    apply Hrun2. unfold cstep. lia.
Qed.
Theorem aend_top_u Pt s1 (e : Z) Pb rho k u : s1 <= 2 * Lp Pt -> (0 <= UO Pt t1 s1 + e)%Z ->
  (e < 0)%Z -> (e mod 4 = 2)%Z -> DDOK Pt e Pb rho k u ->
  exists kA, forall l0 n G g r, Z.of_nat G = (UO Pt t1 s1 + e)%Z ->
    cfgR l0 n (enc (phiO Pt s1)) (tc t1 *> [S0]^^G *> Dd *> [S0]^^(4 + u + g) *> r) -[tm]->+
    cfgR l0 (kA + n) (enc (phiE Pb rho)) (tc tE *> [S0]^^g *> r).
Proof.
  intros Hs1 HG Hneg Hm HD.
  destruct (first_contact Pt t1 s1 e (or_intror eq_refl) Hs1 Hneg HG) as (s & Hs & Hg & HU1 & HR).
  destruct (Ul_phiO_mod4 Pt t1 s (or_intror eq_refl) ltac:(lia)) as [j Hj].
  assert (Hg2 : (UO Pt t1 s + e = 2)%Z) by (unfold UO in *; lia).
  destruct (HD s ltac:(lia) ltac:(lia) HR) as (Y & HY & HI).
  assert (Hused : Z.of_nat (usedF (FO Pt t1) s1 (s1 - s)) = (UO Pt t1 s1 - UO Pt t1 s)%Z)
    by (rewrite usedF_UO by lia; replace (s1 - (s1 - s)) with s by lia; reflexivity).
  exists (3 * k + (3 + 3 * (s1 - s))). intros l0 n G g r HG'.
  assert (EG : G = usedF (FO Pt t1) s1 (s1 - s) + 2) by lia. subst G.
  destruct (iterC_steps k Y tE _ _ u l0 (3 + (3 * (s1 - s) + n)) g r HI) as [t [_ Ht]].
  replace (3 * k + (3 + 3 * (s1 - s)) + n) with (3 * k + (3 + (3 * (s1 - s) + n))) by lia.
  apply jump_then; [lia | lia |].
  eapply progress_evstep_trans.
  - change ([S0]^^2 *> Dd *> [S0]^^(4 + u + g) *> r) with ([S0;S0] *> Dd *> [S0;S0;S0;S0] *> [S0]^^(u + g) *> r).
    apply (dd_sound _ _ l0 (3 * (s1 - s) + n) ([S0]^^(u + g) *> r) HY).
  - exact (without_counter _ _ _ _ Ht).
Qed.
