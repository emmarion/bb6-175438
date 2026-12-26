From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_seeds lin3d18_frame lin3d18_comp.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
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
