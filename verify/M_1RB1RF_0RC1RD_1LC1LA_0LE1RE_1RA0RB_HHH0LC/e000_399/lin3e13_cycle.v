From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d25_comp lin3d27_death lin3m3_child lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3e9_unit lin3e9_inv lin3e11_inv lin3e13_turn.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Lemma gaps_ge2 P rs Xs : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> Forall (RangeZ P) rs ->
  map (fun X => (X - 2)%N) Xs = gapsOf P rs -> Forall (fun X => (2 <= X)%N) Xs.
Proof.
  intros HP HL Hr. revert Xs. induction Hr as [|r rs Hr0 _ IH]; intros Xs E.
  - destruct Xs; [constructor|discriminate].
  - destruct Xs as [|X Xs]; [discriminate|]. cbn [map gapsOf] in E. injection E as E1 E2.
    constructor; [|apply IH; exact E2].
    pose proof (gap_big P r HP HL Hr0) as Hg.
    assert (E3 : (Z.of_N (X - 2) = KR P + 4 - 3 * r)%Z) by (rewrite E1; apply Z2N.id; lia). lia.
Qed.
Theorem e13_turn_chk P0 Wa rhoa na Wb (rho gbc : N) nb ct P1 (sf : N) uf (inc : N) cE lb K0 Ktop W0 r0 G2 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk (S P0) rhoa, false, true) -> rnd Wb = (blk (S P0) (N.to_nat rho), false, true) ->
  (rhoa < Lp (S P0))%nat -> N.to_nat gbc = (3 * rhoa + na + 2)%nat ->
  lin3m3_child.childChk P0 rho gbc ct = Some (P1, sf, uf, inc, cE) ->
  let U := (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat uf)%Z in
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + cOv (S P0) + (cE + G2))) *> Z ->
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR (ls lb K0) (N.to_nat inc + (3 + nb)) (enc (phiO P1 (N.to_nat sf))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr Eg HC U HU Hg HZ.
  pose proof (lin3m3_child.childChk_cert P0 rho gbc ct P1 sf uf inc cE HC) as Cert. rewrite Eg in Cert.
  exact (e13_turn (S P0) Wa rhoa na Wb (N.to_nat rho) nb P1 (N.to_nat sf) cE U (N.to_nat inc) lb K0 Ktop W0 r0 G2 g Z
           HK HW Ha Hb Hr Cert HU Hg HZ).
Qed.
