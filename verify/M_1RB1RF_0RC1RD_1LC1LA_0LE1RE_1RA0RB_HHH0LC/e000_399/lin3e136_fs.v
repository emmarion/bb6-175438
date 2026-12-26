From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d27_death lin3e12_place lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e93_sweep lin3e107_cfold lin3e52_even.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e126_dv lin3e136_gap lin3e136_frz lin3e136_ev.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma zinf n : [S0]^^n *> const s0 = const s0.
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. symmetry. apply const_unfold. Qed.
Section Blank.
Variables (s : sst) (obj : side -> side) (len : nat) (q : nat) (F0 : Z).
Hypothesis Hq : 2 <= q.
Theorem freeze_P_blank k : k <> KV -> StepOKC s obj len (k, [], q, F0) -> (12 * Z.of_nat q <= F0)%Z ->
  forall W G, Rep s W G -> forall l K n, exists Zc,
    cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj (const s0)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB (q - 1) (tc (kT k) *> const s0)) /\
    (Z.of_nat Zc = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 - 4 * Z.of_nat q - 4 - Z.of_nat (tlen (kT k)))%Z.
Proof.
  intros Hk HS HL W G HR l K n. set (g2 := Z.to_nat (F0 + 2 * Z.of_nat q + 4 + cwx q) + 12 * q).
  assert (Hc : (0 <= cwx q)%Z) by (unfold cwx; lia).
  destruct (freeze_P_after s obj len q F0 g2 Hq ltac:(unfold g2; lia) k Hk HS HL ltac:(unfold gfrz, g2; lia) W G HR l K n (const s0)) as (Zc & R & E).
  exists Zc. rewrite !zinf in R. split; [exact R|exact E].
Qed.
Theorem freeze_V_blank : StepOKC s obj len (KV, [], q, F0) -> (12 * Z.of_nat q <= F0)%Z ->
  forall W G, Rep s W G -> forall l K n, exists Zc,
    cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj (const s0)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (lin3e52_even.fzV q (const s0)) /\
    (Z.of_nat Zc = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 - 4 * Z.of_nat q)%Z.
Proof.
  intros HS HL W G HR l K n. set (g2 := Z.to_nat (F0 + 2 * Z.of_nat q + 4 + cwx q) + 12 * q).
  assert (Hc : (0 <= cwx q)%Z) by (unfold cwx; lia).
  destruct (freeze_V_after s obj len q F0 g2 Hq ltac:(unfold g2; lia) HS HL ltac:(unfold gfrz, g2; lia) W G HR l K n (const s0)) as (Zc & R & E).
  exists Zc. rewrite !zinf in R. split; [exact R|exact E].
Qed.
Theorem death_E_blank h : StepOKC s obj len (KE, [h], q, F0) -> (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z ->
  forall W G, Rep s W G -> forall l n, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj (const s0)) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Db *> const s0) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 3)%Z.
Proof.
  intros HS HL W G HR l n. set (g2 := Z.to_nat (F0 + p4 (S q) + 8 * Z.of_nat (Lp (q - 1)) + 8) + 12 * q).
  destruct (death_E_after s obj len q F0 g2 Hq ltac:(unfold g2; lia) h HS HL ltac:(unfold gdead, g2; lia) W G HR l n (const s0)) as (X & R & E).
  exists X. rewrite !zinf in R. split; [exact R|exact E].
Qed.
Theorem death_V_blank h : StepOKC s obj len (KV, [h], q, F0) -> (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z ->
  forall W G, Rep s W G -> forall l n, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj (const s0)) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Dv *> const s0) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q + 1)%Z.
Proof.
  intros HS HL W G HR l n. set (g2 := Z.to_nat (F0 + p4 (S q) + 8 * Z.of_nat (Lp (q - 1)) + 8) + 12 * q).
  destruct (death_V_after s obj len q F0 g2 Hq ltac:(unfold g2; lia) h HS HL ltac:(unfold gdead, g2; lia) W G HR l n (const s0)) as (X & R & E).
  exists X. rewrite !zinf in R. split; [exact R|exact E].
Qed.
Theorem death_1_blank h : StepOKC s obj len (K1, [h], q, F0) -> (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z ->
  forall W G, Rep s W G -> forall l n, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj (const s0)) -[tm]->+
    ls l [2; X] {{C}}> [S1] *> [S0]^^(6 * Lp (q - 1) + 2) *>
      trainR (lin3e12_place.dtr (q - 1)) (mk6 *> [S0]^^6 *> lin3d27_death.Ddeath *> const s0) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 4)%Z.
Proof.
  intros HS HL W G HR l n. set (g2 := Z.to_nat (F0 + p4 (S q) + 8 * Z.of_nat (Lp (q - 1)) + 8) + 12 * q).
  destruct (death_1_after s obj len q F0 g2 Hq ltac:(unfold g2; lia) h HS HL ltac:(unfold gdead, g2; lia) W G HR l n (const s0)) as (X & R & E).
  exists X. rewrite !zinf in R. split; [exact R|exact E].
Qed.
End Blank.
Definition tofs (k : kd) : Z := match k with KE => (-3)%Z | K1 => (-4)%Z | KV => 1%Z end.
