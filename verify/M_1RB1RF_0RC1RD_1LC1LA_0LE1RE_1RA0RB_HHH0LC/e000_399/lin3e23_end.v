From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3d44_partial.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d28_dd lin3d24_leftend lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma trainR_app A : forall B r, trainR (A ++ B) r = trainR A (trainR B r).
Proof. induction A as [|h A IH]; intros B r; [reflexivity|]. cbn [app trainR]. rewrite IH. reflexivity. Qed.
Lemma hc_p p : 1 <= p -> lin3d32_climb.hc p = 6 * Lp p :: lin3d32_climb.hc (p - 1).
Proof. destruct p as [|q]; [lia|]. intros _. replace (S q - 1) with q by lia. reflexivity. Qed.
Theorem stop_state p KAc gA0 gB0 k Fb R : 1 <= p ->
  (forall i, i < k -> mOK (S p) (eA p gA0 gB0 i) (HA p gA0 gB0 i)) ->
  SA p KAc gA0 gB0 k Fb R -[tm]->*
  cfgR (ls 0inf (dstk (map (mA p gA0 gB0) (seq 0 k)) ++ KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(Z.to_nat (Uout (S p) + eA p gA0 gB0 k)) *>
     trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Proof.
  intros Hp HA1. unfold SA. rewrite trainR_app. change (trainR [gd p] ?x) with (mk6 *> [S0]^^(gd p) *> x).
  rewrite (hc_p p Hp). cbn [trainR]. fold (gd p).
  set (X := mk6 *> [S0]^^(gd p) *> trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
  pose proof (walk_run (S p) ltac:(lia) (map (HA p gA0 gB0) (seq 0 k) ++ []) (eA p gA0 gB0 0) (ls 0inf (KAc ++ KA)) X) as W.
  rewrite (wEnd_seq (S p) ltac:(lia) (eA p gA0 gB0) (HA p gA0 gB0) (eA_S p gA0 gB0) k 0 []) in W.
  rewrite (wMs_seq (S p) ltac:(lia) (eA p gA0 gB0) (HA p gA0 gB0) (eA_S p gA0 gB0) k 0 []) in W.
  cbn [Nat.add wEnd wMs] in W. rewrite !app_nil_r in W. rewrite <- gA0_eq, <- ls_app' in W.
  2: exact Hp.
  apply W. rewrite <- (app_nil_r (map _ _)).
  apply (wOK_seq (S p) ltac:(lia) (eA p gA0 gB0) (HA p gA0 gB0) (eA_S p gA0 gB0) k 0 []).
  - intros i Hi. apply HA1. lia.
  - exact I.
Qed.
Local Open Scope Z_scope.
Theorem stop_ok p c gA0 gB0 KAc k Fb R : (1 <= p)%nat -> 0 <= gA0 -> 0 <= gB0 -> cstOK p c = true ->
  affL p c k (gA0 - cUA c) (gB0 - cUB c) = true ->
  SA p KAc (Z.to_nat gA0) (Z.to_nat gB0) k Fb R -[tm]->*
  cfgR (ls 0inf (dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 k)) ++ KAc ++ KA)) 2
    (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(Z.to_nat (cUA c + zA p c gA0 gB0 k)) *>
     trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Proof.
  intros Hp HgA HgB HC HL.
  assert (HAff : forall i, (i < k)%nat -> affOK p c gA0 gB0 i = true).
  { intros i Hi. apply (affL_ok p c gA0 gB0 Hp k O HL). lia. }
  pose proof (z_eq p c gA0 gB0 Hp HgA HgB HC k HAff) as HZ.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  destruct (HZ k (le_n k)) as [Ek _]. rewrite <- Ek, <- EUA.
  apply stop_state; [exact Hp|].
  intros i Hi. destruct (HZ i ltac:(lia)) as [E1 _]. destruct (HZ (S i) ltac:(lia)) as [E2 _].
  destruct (affOK_ok p c gA0 gB0 i (HAff i Hi)) as ((A1 & A2 & A3 & A4) & _).
  unfold mOK. rewrite <- eA_S, E1, E2, ETA, EUA. auto.
Qed.
Local Close Scope Z_scope.
Definition Start (p : nat) (KAc : list nat) (G Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Local Open Scope Z_scope.
Section StartZ.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB0 : Z).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Definition x0N : N := xs (x0Kap kap) (DKap kap) 0.
Definition G0Z : Z := EvF K + 2 - Z.of_N (x0N + 2 * 4 ^ N.of_nat (S p)).
Definition n0Z : Z := aK p K x0N (Z.to_N G0Z) - 2.
Definition dBZ : Z := (WA p - cCA c - 3 * zA p c gA0 gB0 0) - gB0.
Definition y0Z : Z := n0Z - dBZ - cUB c.
Definition Fb1Z : Z := y0Z - cKd c.
Definition c0B (Fb0 : N) : bool :=
  (6 <=? G0Z) && (4100 <=? Fb0)%N && (0 <=? gK p K x0N Fb0) && (NB0 <=? n0Z) && (0 <=? dBZ) && (dBZ <=? n0Z) &&
  (cKd c <=? y0Z) && (NA <=? gdZ p) && (1 <=? WA p - cCA c - 3 * zA p c gA0 gB0 0).
End StartZ.
