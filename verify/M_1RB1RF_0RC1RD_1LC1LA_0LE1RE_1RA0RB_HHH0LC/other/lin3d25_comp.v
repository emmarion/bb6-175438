From BusyCoq Require BB62 Helper TM.
From L3 Require lin3s_shed.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_even lin3d18_lock.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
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
