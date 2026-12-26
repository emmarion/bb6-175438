From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d23_casc lin3s_shed.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d16_seeds lin3d18_frame lin3d18_late lin3d25_comp lin3d26_hand lin3d27_late.
From Coq Require Import List Arith Lia ZArith NArith.
Import ListNotations.
Local Open Scope nat_scope.
Definition LateComp (n : nat) : Prop := exists s, 1 <= s <= pk n /\
  (UO (pk n) t1 s + eBk n = 0)%Z /\ (UO (pk n) t1 (s - 1) = UO (pk n) t1 s - 4)%Z /\
  iterw s (blk (pk n) (s - 1) ++ [pC]) = pA :: blk (pk n) (Lp (pk n) - 2 - wk (n - 1)).
Lemma wk_room n : 1 <= n -> wk (n - 1) + 2 <= Lp (pk n).
Proof.
  intro H. destruct n as [|n]; [lia|]. replace (S n - 1) with n by lia.
  unfold pk, wk. pose proof (Lp_ge4 (46 * Lp n + 12)) as L.
  replace (46 * Lp n + 13) with (S (46 * Lp n + 12)) by lia. pose proof (Lp_pos n). lia.
Qed.
Lemma wk_law n : 1 <= n -> (3 * Z.of_nat (wk (n - 1)) = cA (pk n) + 3 * eBk n - 2)%Z.
Proof.
  intro H. destruct n as [|n]; [lia|]. replace (S n - 1) with n by lia.
  rewrite cA_closed. destruct (level_closed n) as (_ & _ & _ & _ & HB & _). rewrite HB.
  unfold wk. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. lia.
Qed.
Theorem late_entry_level n : 1 <= n -> LateComp n ->
  forall s0 l0 nf H r, s0 <= 2 * Lp (pk n) -> (0 <= UO (pk n) t1 s0 + eBk n)%Z ->
  (Z.of_nat H = 2 ^ muZ (pk n) - 3 * z0k n - cA (pk n))%Z ->
  exists G h, Z.of_nat G = (UO (pk n) t1 s0 + eBk n)%Z /\
    (Z.of_nat h - UO (pk n) t1 (2 * Lp (pk n) - 2 - wk (n - 1)) = z1k n)%Z /\
    cfgR l0 nf (enc (phiO (pk n) s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (lin3s_shed.shed_base l0 (3 + (3 * s0 + nf))) 2 (enc (phiO (pk n) (2 * Lp (pk n) - 2 - wk (n - 1))))
         (tc t1 *> [S0]^^h *> r).
Proof.
  intros Hn (s & Hs & HU & HU1 & HW) s0 l0 nf H r Hs0 HG HH.
  set (P := pk n) in *. pose proof (wk_room n Hn) as HR. fold P in HR.
  set (rho := Lp P - 2 - wk (n - 1)) in *.
  assert (Erho : rho + Lp P = 2 * Lp P - 2 - wk (n - 1)) by (unfold rho; lia).
  assert (Hlaw : (Z.of_nat H - 3 * Z.of_nat (rho + Lp P) - 6 + eBk n = z1k n)%Z).
  { pose proof (wk_law n Hn) as W. fold P in W.
    pose proof (proj2 (late_law_iff P (rho + Lp P) (eBk n) (Z.of_nat H))) as L.
    rewrite L by (rewrite Erho; rewrite Nat2Z.inj_sub by lia; rewrite Nat2Z.inj_sub by lia; lia).
    rewrite HH. unfold z1k. fold P. lia. }
  assert (Hz1 : (0 < z1k n)%Z).
  { destruct n as [|n']; [clear - Hn; lia|]. destruct (level_closed n') as (_ & _ & _ & _ & _ & _ & H1 & _).
    rewrite H1. pose proof (Lp_pos n'). lia. }
  assert (HUn : (0 <= UO P t1 (rho + Lp P))%Z) by (apply UO_nonneg; [right; reflexivity | lia]).
  destruct (late_entry_machine P s0 s rho (eBk n) l0 nf H r Hs Hs0 ltac:(unfold rho; lia) HU HU1 HG HW ltac:(lia))
    as (G & h & HG' & Hh & Hrun).
  exists G, h. rewrite <- Erho. split; [exact HG'|]. split; [lia | exact Hrun].
Qed.
Lemma UO_calc P s : s <= 2 * Lp P ->
  UO P t1 s = (3 * Z.of_nat s + Z.of_nat (dsum (phiON P 0)) - Z.of_nat (dsum (phiON P (N.of_nat s))))%Z.
Proof.
  intro Hs. rewrite UO_formula by exact Hs. rewrite lin3d23_casc.phiON_eq.
  change 0%N with (N.of_nat 0). rewrite lin3d23_casc.phiON_eq. reflexivity.
Qed.
Lemma blk_rho_N n : 1 <= n ->
  blk (pk n) (Lp (pk n) - 2 - wk (n - 1)) = blkFast (pk n) (LpN (pk n) - 2 - N.of_nat (wk (n - 1)))%N.
Proof.
  intro Hn. pose proof (wk_room n Hn). rewrite blkFast_eq, <- blkN_eq. f_equal. rewrite LpN_eq. lia.
Qed.
Lemma blk_small P k : blk P k = blkFast P (N.of_nat k).
Proof. rewrite blkFast_eq, blkN_eq. reflexivity. Qed.
Lemma le2Lp P s : s <= P -> s <= 2 * Lp P.
Proof. intro H. pose proof (Lp_ge P). lia. Qed.
Ltac late_level n s :=
  exists s;
  assert (Hsp : s <= pk n) by (cbn [pk Lp]; lia);
  split; [lia|];
  pose proof (le2Lp (pk n) s Hsp) as Hs2;
  pose proof (le2Lp (pk n) (s - 1) (Nat.le_trans _ _ _ (Nat.le_sub_l s 1) Hsp)) as Hs1;
  split; [rewrite (UO_calc _ _ Hs2); destruct (level_closed (n - 1)) as (_ & _ & _ & _ & HB & _);
          change (S (n - 1)) with n in HB; rewrite HB; vm_compute; reflexivity|];
  split; [rewrite (UO_calc _ _ Hs2), (UO_calc _ _ Hs1); vm_compute; reflexivity|];
  rewrite (blk_rho_N n ltac:(lia)), blk_small; vm_compute; reflexivity.
Theorem LateComp_1 : LateComp 1.
Proof. late_level 1%nat 17%nat. Qed.
