From BusyCoq Require BB62 Helper TM.
From L3 Require lin3m2_ahalf lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3m3_child lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e21_res lin3e78_old lin3e36_resK lin3e16_turn lin3e16_res lin3e79_can.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma chk_shift ka a : 3 <= ka ->
  chk ka (i0K ka + a) = (nk (P0K ka) (dK ka) (G0K ka) a, Wk (P0K ka) (dK ka) (G0K ka) a) /\
  rkA ka (i0K ka + a) = rk (P0K ka) (dK ka) (G0K ka) a.
Proof.
  intro Hk. unfold chk, rkA, nk, Wk, rk, Bk, wk, hk, Yk, G0K.
  rewrite (gk_GK ka Hk (i0K ka) a), (gk_GK ka Hk 0 (i0K ka + a)). split; reflexivity.
Qed.
Theorem pop_pair ka nn i ct P1 (sf : N) uf (inc : N) cEc l Ktop W0 r0 G2 g Z :
  3 <= ka -> fitsK ka nn -> S i <= i0K ka + nn ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  lin3m3_child.childChk (P0K ka) (N.of_nat (rkA ka (S i))) (N.of_nat (3 * rkA ka i + fst (chk ka i) + 2)) ct = Some (P1, sf, uf, inc, cEc) ->
  (sf <= 2 * LpN P1)%N ->
  (lin3d25_comp.Uout (P0K ka) + lin3d27_death.Kd (P0K ka) + Z.of_nat uf <= Z.of_nat G2)%Z ->
  Z.of_nat g = (Z.of_nat G2 - (lin3d25_comp.Uout (P0K ka) + lin3d27_death.Kd (P0K ka) + Z.of_nat uf))%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S (P0K ka)) tE) (rkA ka i) (rkA ka i) + lin3m2_ahalf.cOv (S (P0K ka)) + (cEc + G2))) *> Z ->
  P1 = 2 * P0K ka + 3 /\
  lin3w_wipe.CHr (resN l [chk ka i; chk ka (S i)]) Ktop W0 r0 -[tm]->+
  cfgR l (N.to_nat inc + (3 + fst (chk ka (S i)))) (enc (phiO P1 (N.to_nat sf))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros Hk Hfit Hi HK HW HC Hsf HU Hg HZ.
  destruct (chk_can ka nn i Hk Hfit ltac:(lia)) as [Ha Hr]. destruct (chk_can ka nn (S i) Hk Hfit Hi) as [Hb _].
  rewrite <- (Nat2N.id (rkA ka (S i))) in Hb.
  destruct (e16_turn (P0K ka) (snd (chk ka i)) (rkA ka i) (fst (chk ka i)) (snd (chk ka (S i))) _ _ (fst (chk ka (S i)))
              ct P1 sf uf inc cEc l [] Ktop W0 r0 G2 g Z HK HW Ha Hb Hr (Nat2N.id _) HC Hsf HU Hg HZ) as (E1 & _ & _ & Run).
  split; [exact E1 | exact Run].
Qed.
