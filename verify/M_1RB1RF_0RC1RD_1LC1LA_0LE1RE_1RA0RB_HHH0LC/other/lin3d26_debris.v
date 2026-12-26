From BusyCoq Require Helper.
From L3 Require lin3s_shed.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d25_comp.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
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
