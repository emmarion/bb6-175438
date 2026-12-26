From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3r20_round lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_ddj lin3e17_law.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Theorem Ev_wE hb u : NF u ->
  (Ev (wEof hb u) + 32 * Ev (u ++ [pB; pDp; pB]) =
   2048 * 4 ^ Z.of_nat (S (length u)) * (Z.of_nat (hdd hb) + 1) + 12)%Z.
Proof.
  intro Hu. unfold wEof. rewrite (Ev_app u _ Hu), (Ev_app (shp (hdd hb) u) _ (shp_NF u (hdd hb))).
  pose proof (Tv_shp u (hdd hb) (hdd_le1 hb) Hu) as ET. apply (f_equal Z.of_N) in ET.
  rewrite !N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, !nat_N_Z in ET.
  pose proof (lastlo_le u (hdd hb) (hdd_le1 hb) Hu) as Hl.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  set (p := (4 ^ Z.of_nat (length u))%Z) in *.
  assert (E1 : Ev [pB; pDp; pB] = 120%Z) by reflexivity.
  rewrite E1. cbn [length].
  change (4 ^ Z.of_nat 3)%Z with 64%Z. change (4 ^ Z.of_nat 6)%Z with 4096%Z.
  change (Z.of_N 4) with 4%Z in ET. change (Z.of_N 2) with 2%Z in ET. change (Z.of_N 1) with 1%Z in ET.
  destruct (lastlo (hdd hb) u) as [|[|k]]; [| |lia].
  - assert (E2 : Ev [mkp 0 0; pD; pC; pD; pC; pDp] = 4364%Z) by reflexivity. rewrite E2.
    change (Z.of_nat 0) with 0%Z in ET. lia.
  - assert (E2 : Ev [mkp 1 0; pD; pC; pD; pC; pDp] = 12556%Z) by reflexivity. rewrite E2.
    change (Z.of_nat 1) with 1%Z in ET. lia.
Qed.
Lemma cells_wE hb u : NF u -> (cellsW (wEof hb u) + 2 = cellsW (u ++ [pB; pDp; pB]) + N.of_nat (hdd hb))%N.
Proof.
  intro Hu. pose proof (wE_dg hb u Hu) as E. apply (f_equal dsum) in E.
  rewrite !dsum_app in E. cbn [dsum itLd] in E.
  pose proof (dsum_dg (wEof hb u)) as D1. pose proof (dsum_dg u) as D2.
  rewrite cellsW_app'. cbn [cellsW ccl]. lia.
Qed.
Definition CB (q : nat) (h : nat) : Z :=
  (32 * cK (q - 1) + 2048 * 4 ^ Z.of_nat (2 * q - 3) * (Z.of_nat h + 1) + Z.of_N (qK (q - 1)) + Z.of_nat h
   + 2 * Z.of_nat q + 26)%Z.
Theorem e17_B_affine q hb w u (n nA : N) : (2 <= q)%nat -> okG w -> length w = q -> NF u ->
  length (u ++ [pB; pDp; pB]) = (2 * q - 1)%nat ->
  Ev (u ++ [pB; pDp; pB]) = (4 ^ Z.of_nat (q - 1) * Ev w - cK (q - 1))%Z ->
  (nA + cellsW (u ++ [pB; pDp; pB]) = n + cellsW w + qK (q - 1))%N ->
  okG (wEof hb u) ->
  (3 * Z.of_N (idx (wEof hb u)) + Z.of_N (nA + 9) + 3 =
   - (32 * 4 ^ Z.of_nat (q - 1) + 1) * Ev w + (3 * Z.of_N (idx w) + Z.of_N n) + CB q (hdd hb))%Z.
Proof.
  intros Hq Hw Lw Hu LZ EZ EQ HE.
  pose proof (idx3 w (okG_fex w Hw)) as I3. rewrite Lw in I3.
  pose proof (idx3 _ (okG_fex _ HE)) as I3E. rewrite wE_length in I3E.
  pose proof (Ev_wE hb u Hu) as EE. pose proof (cells_wE hb u Hu) as EC.
  rewrite length_app in LZ. cbn [length] in LZ.
  replace (S (length u)) with (2 * q - 3)%nat in EE by lia.
  unfold CB. set (A := (4 ^ Z.of_nat (q - 1))%Z) in *. set (B := (4 ^ Z.of_nat (2 * q - 3))%Z) in *.
  rewrite EZ in EE. lia.
Qed.
