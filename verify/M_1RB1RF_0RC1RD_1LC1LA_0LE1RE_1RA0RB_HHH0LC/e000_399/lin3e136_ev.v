From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d27_death lin3e12_place lin3e136_d1 lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e93_sweep lin3e107_cfold lin3e52_even.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e126_dv lin3e136_gap lin3e136_dv lin3e136_frz.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma after_step s obj len k Hd q F0 (g2 : nat) : StepOKC s obj len (k, Hd, q, F0) ->
  forall W G, Rep s W G -> forall l n r, exists W' G' n',
    Rep (k, Hd, q, (F0 - Z.of_nat g2)%Z) W' G' /\ g2 <= N.to_nat G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->* cfgK k Hd W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + cl k Hd W' + N.to_nat G' = n + clS s W + N.to_nat G + len + g2.
Proof.
  intros HS W G HR l n r. destruct (HS W G HR l n ([S0]^^g2 *> r)) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  exists W1, (G1 + N.of_nat g2)%N, n1. cbn [cfgS clS] in *.
  destruct HR1 as (A & B & C & D).
  split; [split; [exact A|]; split; [exact B|]; split; [exact C|]; lia|].
  split; [lia|]. split; [|lia].
  replace (N.to_nat (G1 + N.of_nat g2)) with (N.to_nat G1 + g2) by lia. rewrite zeros_add. exact R1.
Qed.
Section After.
Variables (s : sst) (obj : side -> side) (len : nat) (q : nat) (F0 : Z) (g2 : nat).
Hypothesis Hq : 2 <= q.
Hypothesis Hg2 : 12 * q <= g2.
Theorem death_E_after h : StepOKC s obj len (KE, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (0 <= gdead q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Db *> [S0]^^(Z.to_nat (gdead q (F0 - Z.of_nat g2))) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 3)%Z.
Proof.
  intros HS HL Hg W G HR l n r.
  destruct (after_step s obj len KE [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (death_E h q _ W' G' Hq HR' ltac:(lia) ltac:(lia) Hg l n' r) as (X & R2 & EX).
  exists X. split; [eapply evstep_trans; [exact R1|exact R2]|lia].
Qed.
Theorem death_1_after h : StepOKC s obj len (K1, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (0 <= gdead q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->+
    ls l [2; X] {{C}}> [S1] *> [S0]^^(6 * Lp (q - 1) + 2) *>
      trainR (lin3e12_place.dtr (q - 1)) (mk6 *> [S0]^^6 *> lin3d27_death.Ddeath *> [S0]^^(Z.to_nat (gdead q (F0 - Z.of_nat g2))) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 4)%Z.
Proof.
  intros HS HL Hg W G HR l n r.
  destruct (after_step s obj len K1 [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (lin3e136_d1.death_1 h q _ W' G' Hq HR' ltac:(lia) ltac:(lia) Hg l n' r) as (X & R2 & EX).
  exists X. split; [eapply evstep_progress_trans; [exact R1|exact R2]|lia].
Qed.
Theorem death_V_after h : StepOKC s obj len (KV, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (0 <= gdead q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Dv *> [S0]^^(Z.to_nat (gdead q (F0 - Z.of_nat g2))) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q + 1)%Z.
Proof.
  intros HS HL Hg W G HR l n r.
  destruct (after_step s obj len KV [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (death_V h q _ W' G' Hq HR' ltac:(lia) ltac:(lia) Hg l n' r) as (X & R2 & EX).
  exists X. split; [eapply evstep_trans; [exact R1|exact R2]|lia].
Qed.
Theorem freeze_P_after k : k <> KV -> StepOKC s obj len (k, [], q, F0) ->
  (12 * Z.of_nat q <= F0)%Z -> (0 <= gfrz q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l K n r, exists Zc,
    cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB (q - 1) (tc (kT k) *> [S0]^^(Z.to_nat (gfrz q (F0 - Z.of_nat g2))) *> r)) /\
    (Z.of_nat Zc = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 - 4 * Z.of_nat q - 4 - Z.of_nat (tlen (kT k)))%Z.
Proof.
  intros Hk HS HL Hg W G HR l K n r.
  destruct (after_step s obj len k [] q F0 g2 HS W G HR (ls l K) n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (freeze_P k q _ W' G' Hk Hq HR' ltac:(lia) ltac:(lia) Hg l K n' r) as (Zc & R2 & EX).
  exists Zc. split; [eapply evstep_progress_trans; [exact R1|exact R2]|lia].
Qed.
Theorem freeze_V_after : StepOKC s obj len (KV, [], q, F0) ->
  (12 * Z.of_nat q <= F0)%Z -> (0 <= gfrz q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l K n r, exists Zc,
    cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (lin3e52_even.fzV q ([S0]^^(Z.to_nat (gfrz q (F0 - Z.of_nat g2))) *> r)) /\
    (Z.of_nat Zc = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 - 4 * Z.of_nat q)%Z.
Proof.
  intros HS HL Hg W G HR l K n r.
  destruct (after_step s obj len KV [] q F0 g2 HS W G HR (ls l K) n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (freeze_V q _ W' G' ltac:(lia) HR' ltac:(lia) ltac:(lia) Hg l K n' r) as (Zc & R2 & EX).
  exists Zc. split; [eapply evstep_progress_trans; [exact R1|exact R2]|lia].
Qed.
Definition gback (h : nat) : nat := Z.to_nat (- (F0 - Z.of_nat g2 + Z.of_nat h * p4 (S q) + bk q h)).
Theorem backoff_after k h : k <> KV -> StepOKC s obj len (k, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (F0 - Z.of_nat g2 + Z.of_nat h * p4 (S q) + bk q h <= 0)%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->* cfgK k [0] (W0 (q - 1)) (ls l [2; X]) 2 ([S0]^^(gback h) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 3 - Z.of_nat (tlen (kT k)))%Z /\
    (X + 4) + 2 + cl k [0] (W0 (q - 1)) + gback h = n + clS s W + N.to_nat G + len + g2.
Proof.
  intros Hk HS HL HB W G HR l n r.
  destruct (after_step s obj len k [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (backoff k h q _ W' G' Hk Hq HR' ltac:(lia) ltac:(lia) HB) as (_ & F).
  destruct (F l n' r) as (X & R2 & EX & QX).
  exists X. split; [eapply evstep_trans; [exact R1|exact R2]|]. split; [lia|]. unfold gback. lia.
Qed.
End After.
