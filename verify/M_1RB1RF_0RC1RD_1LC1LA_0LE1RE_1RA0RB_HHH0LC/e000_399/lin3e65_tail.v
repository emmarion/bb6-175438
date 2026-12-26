From BusyCoq Require BB62 Helper TM.
From L3 Require lin3s13_konst lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_seeds lin3d18_frame lin3d20_eA lin3d25_comp lin3d25_train lin3d26_debris lin3d44_partial lin3m1_shed lin3d26_hand lin3d27_levels lin3d27_orbit lin3e57_fun.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Module KO := lin3s13_konst.
Local Open Scope Z_scope.
Definition tokB3 (s n : N) : nat := 6 + (3 * N.to_nat s + N.to_nat n).
Definition tokB1 (m : nat) : nat := 3 + mS (2 * Lp (pk (S m)) - 2 - wk m) 2.
Definition gapB (m : nat) : Z := Uout (pk (S m) - 1) + z1k (S m) - Kturn (pk (S m) - 1).
Theorem tailB_run m s nn a H l0 r : LateComp (S m) -> (N.to_nat s <= 2 * Lp (pk (S m)))%nat ->
  Z.of_N a = UO (pk (S m)) t1 (N.to_nat s) + (10 - 58 * Z.of_nat (Lp m)) ->
  Z.of_N H = 2 ^ muZ (pk (S m)) + 1200 * Z.of_nat (Lp m) + 676 ->
  cfgR l0 (N.to_nat nn) (enc (phiO (pk (S m)) (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat a) *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->+
  cfgR (ls (ls l0 [2%nat; tokB3 s nn]) [2%nat; tokB1 m]) 2 (enc (phiO (pk (S m) - 1) (fresh (pk (S m) - 1))))
       (tc t1 *> [S0]^^(Z.to_nat (gapB m)) *> r).
Proof.
  intros HLC Hs Ha HH. set (n := S m) in *. set (P := pk n) in *.
  destruct (level_closed m) as (_ & _ & _ & _ & HB & H0 & _). cbv zeta in HB, H0. fold n in HB, H0.
  pose proof (cA_closed m) as HcA. fold n in HcA. fold P in HcA.
  pose proof (pk_ge n) as Hpk. fold P in Hpk.
  destruct (late_entry_level n ltac:(unfold n; lia) HLC (N.to_nat s) l0 (N.to_nat nn) (N.to_nat H) r Hs
              ltac:(fold P; rewrite HB; lia) ltac:(fold P; rewrite H0, HcA; lia)) as (G & h & HG & Hh & R1).
  fold P in HG, Hh, R1. rewrite HB in HG.
  assert (EG : G = N.to_nat a) by lia. subst G.
  replace (n - 1)%nat with m in Hh, R1 by (unfold n; lia).
  rewrite lin3d26_debris.shed_base_ls in R1.
  pose proof (HyB_const n ltac:(unfold n; lia)) as Hy. fold P in Hy.
  assert (ESP : S (P - 1) = P) by lia.
  pose proof (Lp_pos P) as HLp. pose proof (wk_room n ltac:(unfold n; lia)) as Hwr. fold P in Hwr.
  replace (n - 1)%nat with m in Hwr by (unfold n; lia).
  pose proof (shed_x (P - 1) (2 * Lp P - 2 - wk m) (z1k n) h (Z.to_nat (gapB m))
                (ls l0 [2%nat; (3 + (3 + (3 * N.to_nat s + N.to_nat nn)))%nat]) 2 r ltac:(lia)
                ltac:(rewrite ESP; lia) ltac:(rewrite ESP; lia) ltac:(unfold gapB; fold n; fold P; lia)) as R2.
  rewrite ESP in R2.
  eapply progress_trans; [exact R1|].
  exact R2.
Qed.
Lemma gapB_val m : (lin3s9_uo.UoQ (pk (S m) - 1) - KO.KturnF13 (pk (S m) - 1) =? -4) = true ->
  gapB m = 834 + 1382 * Z.of_nat (Lp m).
Proof.
  intro H. apply Z.eqb_eq in H. rewrite Uo_eq, Kt_eq in H.
  destruct (level_closed m) as (_ & _ & _ & _ & _ & _ & H1 & _). cbv zeta in H1.
  unfold gapB. rewrite H1. lia.
Qed.
