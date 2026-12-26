From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_orbit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3m2_ahalf lin3m3_child.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e20_zone lin3e774_merge lin3e13_turn.
Theorem carry_merges P s n G i m P0 ct P' s2 uf inc c g G2 g2 l r :
  merges P s n G i m -> (4100 <= g)%N -> PEof P = S P0 ->
  childChk P0 i (g - 4) ct = Some (P', s2, uf, inc, c) ->
  (Uout P0 + Kd P0 + Z.of_nat uf <= Z.of_nat G2)%Z ->
  Z.of_nat g2 = (Z.of_nat G2 - (Uout P0 + Kd P0 + Z.of_nat uf))%Z ->
  cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat G) *>
        trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> WOv (PEof P) *> [S0]^^(c + G2) *> r)) -[tm]->+
  cfgR l (N.to_nat (inc + m)) (enc (phiO P' (N.to_nat s2))) (tc t1 *> [S0]^^g2 *> r).
Proof.
  intros [Hr R] Hg EP HC HU Hg2. rename i into rhoE. rename m into nE.
  remember (PEof P) as PE eqn:EQ. clear EQ.
  pose proof (R g l (WOv PE *> [S0]^^(c + G2) *> r) Hg) as R1.
  eapply progress_trans; [exact R1|].
  pose proof (childChk_run P0 rhoE (g - 4) ct P' s2 uf inc c l [] (N.to_nat nE) G2 g2 r HC ltac:(lia) ltac:(lia)) as R2.
  cbn [ls] in R2.
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rhoE)) as EF. rewrite N2Nat.id in EF. rewrite EF. cbn [phiF fst].
  rewrite lin3d31_orbit.phiE_N, WOv_D7, lin3d31_orbit.phiO_N. subst PE.
  replace (N.to_nat (inc + nE)) with (N.to_nat inc + N.to_nat nE) by lia.
  exact R2.
Qed.
