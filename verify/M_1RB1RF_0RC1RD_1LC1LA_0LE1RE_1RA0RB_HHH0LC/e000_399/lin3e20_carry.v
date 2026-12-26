From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_orbit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3m2_ahalf lin3m3_child lin3r13_psi lin3e13_turn lin3e16_child lin3e17_valb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Theorem e20_carry q s n G hs PE rhoE nE P0 ct P' s2 uf inc c g G2 g2 l r :
  mergeB q s n G hs = Some (PE, rhoE, nE) -> (4100 <= g)%N -> PE = S P0 ->
  childChk P0 rhoE (g - 4) ct = Some (P', s2, uf, inc, c) ->
  (Uout P0 + Kd P0 + Z.of_nat uf <= Z.of_nat G2)%Z ->
  Z.of_nat g2 = (Z.of_nat G2 - (Uout P0 + Kd P0 + Z.of_nat uf))%Z ->
  P' = (2 * PE + 1)%nat /\ PE = (q + length hs + 3)%nat /\
  cfgR l (N.to_nat n) (enc (phiO q (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat G) *>
        trainR (map N.to_nat hs) (Dd *> [S0]^^(N.to_nat g) *> WOv PE *> [S0]^^(c + G2) *> r)) -[tm]->+
  cfgR l (N.to_nat (inc + nE)) (enc (phiO P' (N.to_nat s2))) (tc t1 *> [S0]^^g2 *> r).
Proof.
  intros EM Hg EP HC HU Hg2.
  destruct (mergeB_ok q s n G hs PE rhoE nE g l (WOv PE *> [S0]^^(c + G2) *> r) EM Hg) as (EPE & Hr & R1).
  destruct (childChk_law _ _ _ _ _ _ _ _ _ HC) as (E1 & _).
  split; [lia|]. split; [exact EPE|].
  eapply progress_trans; [exact R1|].
  pose proof (childChk_run P0 rhoE (g - 4) ct P' s2 uf inc c l [] (N.to_nat nE) G2 g2 r HC ltac:(lia) ltac:(lia)) as R2.
  cbn [ls] in R2.
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rhoE)) as EF. rewrite N2Nat.id in EF. rewrite EF. cbn [phiF fst].
  rewrite lin3d31_orbit.phiE_N, WOv_D7, lin3d31_orbit.phiO_N. subst PE.
  replace (N.to_nat (inc + nE)) with (N.to_nat inc + N.to_nat nE) by lia.
  exact R2.
Qed.
Theorem e20_carry_value P0 rhoE gbc ct P' s2 uf inc c :
  childChk P0 rhoE gbc ct = Some (P', s2, uf, inc, c) -> (s2 <= 2 * LpN P')%N ->
  (15 * psi (FO P' tE) s2 =
     22 * FF P0 ^ 2 - 120 * (Z.of_nat P0 + 3) * (FF P0 + 1) - 127
     - 30 * FF P0 * (psi (FE (S P0) tE) rhoE - Z.of_N gbc) - 15 * (Z.of_nat uf - 4))%Z /\
  (3 * (Z.of_N inc + cO P' s2) =
     3 * cE (S P0) rhoE + 3 * Z.of_N gbc + 2 * FF P0 + 12 * Z.of_nat P0 + 43 + 3 * Z.of_nat uf)%Z.
Proof. intros HC Hs. destruct (child_value _ _ _ _ _ _ _ _ _ HC Hs) as (_ & A & B). split; assumption. Qed.
