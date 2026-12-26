(* lin3xi3_band: the boolean band test collB from the rest in units of X2 = p4 (2 P), p = 2 P + 2 (twin of lin3w58_band.tight_of_rest) *)
From L3 Require lin3b1_jump lin3c1_entry lin3d18_late lin3e0_fastphi lin3e105_skel lin3e111_marg lin3e123_tg lin3e126_foldz lin3e136_gap lin3e17_any lin3e51_wakef lin3e82_word lin3e93_sweep lin3k_phi lin3v07_zero lin3e98_frz0 lin3w58_desc lin3w58_life lin3w58_tight lin3w58_band lin3xi3_cell.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3k_phi lin3e0_fastphi lin3e51_wakef lin3e105_skel lin3e111_marg lin3e123_tg lin3e93_sweep lin3e93_frz lin3v07_zero lin3e98_frz0 lin3w58_life lin3w58_desc lin3w58_band lin3xi3_cell.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Theorem coll_of_rest P g : 64 <= P -> g mod 4 = 3 ->
  ((p4 (2 * P) <= Z.of_nat g <= 63 * p4 (2 * P))%Z \/ (65 * p4 (2 * P) <= Z.of_nat g <= 127 * p4 (2 * P))%Z) ->
  collB (2 * P + 2) (N.of_nat g) = true.
Proof.
  intros HP M4 HB. set (p := 2 * P + 2).
  destruct (fzcl_m4 p ltac:(unfold p; lia)) as (k & Ek & Bk).
  pose proof (frz_room0 p) as R0. rewrite <- lin3e51_wakef.fzcl_eq, Ek in R0.
  assert (Em : mf p <= 48 * (P * P) + 200 * P) by (unfold mf, p; nia).
  assert (BIG : (48 * (4 * (48 * Z.of_nat (P * P) + 200 * Z.of_nat P) + 200 * Z.of_nat P) <= p4 (2 * P))%Z).
  { pose proof (lin3e123_tg.BQ_UU (2 * P) ltac:(lia)) as V.
    unfold lin3e123_tg.UU in V. change (2 ^ 32)%Z with 4294967296%Z in V.
    assert (Z.of_nat (P * P) <= BQ (2 * P))%Z.
    { Local Transparent BQ. unfold BQ. cbv zeta. polys (2 * P). unfold mqZ, mdZ, mrZ, mfZ in *. nia. }
    Local Opaque BQ. nia. }
  assert (E1 : (p4 (S p) = 3 * Z.of_nat (Lp p) + 1)%Z) by apply lin3e136_gap.p4_Lp.
  assert (E2 : (p4 (S p) = 64 * p4 (2 * P))%Z).
  { replace (S p) with (S (S (S (2 * P)))) by (unfold p; lia). rewrite !lin3e105_skel.p4S'. lia. }
  assert (P4m : exists c, p4 (2 * P) = (4 * c)%Z).
  { exists (p4 (2 * P - 1)). rewrite <- lin3e105_skel.p4S'. f_equal. lia. }
  destruct P4m as (c & Ec).
  pose proof (LpN_eq p) as L0. pose proof (lin3d18_late.Lp_ge p) as LG.
  assert (Ee : (Z.of_N (collE p (N.of_nat g)) = Z.of_nat g + 4 * Z.of_nat k - 4 * Z.of_nat p - 12)%Z).
  { unfold collE, bnE. rewrite L0. unfold p in *. lia. }
  assert (R3 : (collE p (N.of_nat g) mod 4 = 3)%N).
  { apply N2Z.inj. rewrite N2Z.inj_mod, Ee. pose proof (Nat.div_mod_eq g 4) as D. rewrite M4 in D.
    replace (Z.of_nat g + 4 * Z.of_nat k - 4 * Z.of_nat p - 12)%Z with (3 + (Z.of_nat (g / 4) + Z.of_nat k - Z.of_nat p - 3) * 4)%Z by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  unfold collB. cbv zeta. rewrite R3.
  replace (2 <=? p) with true by (symmetry; apply Nat.leb_le; unfold p; lia).
  replace (N.leb (bnE p) (N.of_nat g + 8 * LpN p)) with true by (symmetry; apply N.leb_le; unfold bnE; rewrite L0; unfold p in *; lia).
  assert (Pol : polyL p <= 4 * (48 * (P * P) + 200 * P + 1) + 24 * P + 36) by (unfold polyL, p in *; lia).
  generalize dependent (collE p (N.of_nat g)). intros e Ee R3. generalize dependent (polyL p). intros pol Pol.
  replace (N.leb (N.of_nat pol + 12 * N.of_nat p) (2 * e)) with true by (symmetry; apply N.leb_le; unfold p in *; lia).
  cbn [andb]. rewrite andb_true_r. apply orb_true_iff. destruct HB as [HB|HB].
  - left. apply N.leb_le. unfold p in *. lia.
  - right. apply andb_true_iff. split; apply N.leb_le; unfold p in *; lia.
Qed.
