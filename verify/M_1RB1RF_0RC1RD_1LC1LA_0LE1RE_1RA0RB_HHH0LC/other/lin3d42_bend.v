From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d14_kappa lin3d18_frame lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma dstk_app42 A B : dstk (A ++ B) = dstk B ++ dstk A.
Proof.
  induction A as [|a A IH]; cbn [app dstk]; [rewrite app_nil_r; reflexivity|].
  rewrite IH, app_assoc. reflexivity.
Qed.
Definition mshedB (P n : nat) : nat := 3 + (3 * (2 * Lp P - 2) + n).
Lemma life_shed p l0 n G r : 1 <= p ->
  (0 <= Z.of_nat G - Uout (S (S p)) - Kturn (S p) + Uout (S p))%Z ->
  exists G2, Z.of_nat G2 = (Z.of_nat G - Uout (S (S p)) - Kturn (S p) + Uout (S p))%Z /\
    cfgR l0 n (enc (phiO (S (S p)) (2 * Lp (S (S p)) - 2))) (tc t1 *> [S0]^^G *> r) -[tm]->+
    cfgR (ls l0 (dstk [mshedB (S (S p)) n])) 2 (enc (phiO (S p) (2 * Lp (S p) - 2))) (tc t1 *> [S0]^^G2 *> r).
Proof.
  intros Hp HG.
  assert (HKt : (0 <= Uout (S p) <= Kturn (S p))%Z).
  { pose proof (lin3d26_debris.Ul_top (S p) ltac:(lia)) as U.
    destruct (UO_step (S p) t1 (2 * Lp (S p) - 1) (or_intror eq_refl) ltac:(pose proof (Lp_pos (S p)); lia))
      as (c & E & _ & _).
    replace (2 * Lp (S p) - 1 - 1) with (2 * Lp (S p) - 2) in E by lia.
    pose proof (UO_nonneg (S p) t1 (2 * Lp (S p) - 2) (or_intror eq_refl) ltac:(lia)).
    unfold Uout, Kturn. lia. }
  destruct (shed_margin (S p) t1 0 l0 (3 * (2 * Lp (S (S p)) - 2) + n) r (or_intror eq_refl) ltac:(lia))
    as (c & _ & Hc0).
  set (G2 := G - Z.to_nat (Uout (S (S p))) - c).
  destruct (shed_margin (S p) t1 G2 l0 (3 * (2 * Lp (S (S p)) - 2) + n) r (or_intror eq_refl) ltac:(lia))
    as (c' & Hsh & Hc).
  assert (Ecc : c' = c) by (unfold UO in *; lia). subst c'.
  assert (HcK : (Z.of_nat c = Kturn (S p) - Uout (S p))%Z)
    by (unfold Uout, UO, Kturn, muZ in *; lia).
  assert (HUo : (0 <= Uout (S (S p)))%Z) by (apply UO_nonneg; [right; reflexivity | lia]).
  destruct (life_out (S (S p)) l0 n (c + G2) r ltac:(lia)) as (u & Hu & Hlife).
  assert (EG : u + (c + G2) = G) by (unfold G2; lia). rewrite EG in Hlife.
  exists G2. split; [unfold G2; lia|].
  rewrite lin3d26_debris.shed_base_ls in Hsh. cbn [dstk app]. unfold mshedB.
  eapply evstep_progress_trans; [exact Hlife | exact Hsh].
Qed.
