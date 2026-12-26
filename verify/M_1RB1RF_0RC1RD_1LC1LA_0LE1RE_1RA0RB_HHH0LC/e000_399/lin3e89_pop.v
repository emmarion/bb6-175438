From BusyCoq Require BB62 Helper TM.
From L3 Require lin3m2_ahalf lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3m3_child lin3e16_child lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e21_res lin3e78_old lin3e36_resK lin3e16_turn lin3e16_res lin3e79_can lin3e79_pop lin3e89_arr lin3e35_cst lin3r19_jump.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sA (ka a : nat) : Z := sA45 ka a / 45.
Definition nA (ka a : nat) : Z := nA3 ka a / 3.
Definition roomK (ka a : nat) : Z := 2 * gZ ka a + 6 * pZ ka + 30 + 8 * Z.of_N (LpN (P0K ka)).
Lemma usedF_top ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  Z.of_nat (usedF (FE (S (P0K ka)) tE) (rkA ka (i0K ka + a)) (rkA ka (i0K ka + a))) = 2 * gZ ka a + 9 * pZ ka + 21.
Proof.
  intros Hk Hfit Ha.
  destruct (chk_shift ka a Hk) as [_ E2]. rewrite E2.
  destruct (chunk_top ka nn a Hk Hfit Ha) as [Ec Hr].
  destruct (pair_facts ka nn a Hk Hfit Ha) as (R1 & _).
  set (rho := rk (P0K ka) (dK ka) (G0K ka) a) in *.
  rewrite <- nat_N_Z, <- usedFN_eq.
  rewrite (used_psi (FE (S (P0K ka)) tE) (N.of_nat rho) (N.of_nat rho) (or_introl eq_refl)); [| |lia].
  - rewrite N.sub_diag, (psiE_K ka Hk), psiE_cells, Ec. unfold pZ in *. lia.
  - cbn [maxSN]. rewrite LpN_eq. lia.
Qed.
Theorem pop_arr ka nn a l Ktop W0 r0 (R g : nat) Z :
  (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^R *> Z ->
  Z.of_nat R = Z.of_nat g + roomK ka a ->
  lin3w_wipe.CHr (resN l [chk ka (i0K ka + a); chk ka (S (i0K ka + a))]) Ktop W0 r0 -[tm]->+
  cfgR l (Z.to_nat (nA ka a)) (enc (phiO (2 * P0K ka + 3) (Z.to_nat (sA ka a)))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros Hk Hfit Ha HK HW HR ER.
  destruct (arr_cert ka nn a Hk Hfit Ha) as (ct & sf & inc & Hc & Hsf & Es & En & _).
  destruct (chk_shift ka a Hk) as [E1 E2]. destruct (chk_shift ka (S a) Hk) as [E3 E4].
  replace (i0K ka + S a)%nat with (S (i0K ka + a)) in E3, E4 by lia.
  pose proof (U16_K ka Hk) as EU. unfold lin3e16_turn.U16 in EU. pose proof (hu_K ka Hk) as HU0. unfold lin3e16_turn.U16 in HU0.
  pose proof (usedF_top ka nn a Hk Hfit Ha) as EUs. pose proof (cOv_K ka Hk) as EcOv.
  set (U := (lin3d25_comp.Uout (P0K ka) + lin3d27_death.Kd (P0K ka) + 4)%Z) in *.
  set (G2 := (g + Z.to_nat U)%nat).
  assert (HC : lin3m3_child.childChk (P0K ka) (N.of_nat (rkA ka (S (i0K ka + a))))
                 (N.of_nat (3 * rkA ka (i0K ka + a) + fst (chk ka (i0K ka + a)) + 2)) ct =
               Some ((2 * P0K ka + 3)%nat, sf, 4%nat, inc, 4%nat)).
  { rewrite E2, E4, E1. cbn [fst]. exact Hc. }
  assert (HZ : rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S (P0K ka)) tE) (rkA ka (i0K ka + a)) (rkA ka (i0K ka + a)) + lin3m2_ahalf.cOv (S (P0K ka)) + (4 + G2))) *> Z).
  { rewrite HR. f_equal. f_equal. unfold roomK in ER. unfold G2. rewrite EcOv. unfold pZ in *. lia. }
  destruct (pop_pair ka nn (i0K ka + a) ct _ sf 4 inc 4 l Ktop W0 r0 G2 g Z Hk Hfit ltac:(lia) HK HW HC Hsf
              ltac:(unfold G2; fold U; lia) ltac:(unfold G2; fold U; lia) HZ) as [_ Run].
  replace (Z.to_nat (nA ka a)) with (N.to_nat inc + (3 + fst (chk ka (S (i0K ka + a)))))%nat.
  2:{ unfold nA. rewrite <- En, Z.mul_comm, Z.div_mul by lia. rewrite E3. cbn [fst]. lia. }
  replace (Z.to_nat (sA ka a)) with (N.to_nat sf).
  2:{ unfold sA. rewrite <- Es, Z.mul_comm, Z.div_mul by lia. lia. }
  exact Run.
Qed.
