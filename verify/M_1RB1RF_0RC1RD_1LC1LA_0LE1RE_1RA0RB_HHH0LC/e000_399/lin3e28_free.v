From L3 Require lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e16_turn lin3e17_val lin3e17_valb lin3e27_merge lin3e28_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma rho_range q s : s <= 2 * LpN q -> (psi (FO q tE) (LpN q + 1) < psi (FO q tE) s)%Z ->
  (LpN q <? s) = true /\ 1 <= s - LpN q - 1 /\ s - LpN q - 1 < LpN q.
Proof.
  intros Hs Hpsi.
  assert (H : LpN q + 2 <= s).
  { destruct (N.le_gt_cases s (LpN q + 1)) as [Hle|Hgt]; [exfalso|lia].
    assert (Hmx : LpN q + 1 <= maxSN (FO q tE)).
    { change (maxSN (FO q tE)) with (2 * LpN q). pose proof (LpN_pos q). lia. }
    pose proof (psi_mono (FO q tE) (LpN q + 1) (LpN q + 1 - s) (or_introl eq_refl) Hmx ltac:(lia)) as M.
    replace (LpN q + 1 - (LpN q + 1 - s)) with s in M by lia. lia. }
  split; [apply N.ltb_lt; lia|]. split; lia.
Qed.
Theorem mergeB_trail ent p k0 jw s n (K r c : Z) :
  let q := S p in
  let D0 := (2 * 4 ^ Z.of_nat (S p) - (K + Cw q true) + Z.of_N (6 * LpN p - 6))%Z in
  s <= 2 * LpN q -> Z.of_N (bOf q s) = (K - 4 * r)%Z -> (3 * Z.of_N s + Z.of_N n = K - 3 * r)%Z ->
  (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q) < K - 4 * r)%Z ->
  (0 <= D0 + 4 * r <= 4 ^ Z.of_nat p)%Z -> (r mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  mwin ent p k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE) /\ PE = (2 * q + 2)%nat /\
    (3 * Z.of_N rhoE + Z.of_N nE + 3 = (128 * 4 ^ Z.of_nat p + 1) * r + OGc q K true)%Z /\
    (psi (FE PE tE) rhoE = 128 * 4 ^ Z.of_nat p * r + PEc q K true)%Z.
Proof.
  intros q D0 Hs Hb Hsn Hhb Hband Hres HW.
  pose proof (bOf_psi q s Hs) as EB. rewrite Hb in EB.
  destruct (rho_range q s Hs ltac:(clear - EB Hhb; lia)) as (Ehb & Hr1 & Hr2).
  destruct (mergeB_res ent p k0 jw s n K r c) as (PE & rhoE & nE & EM).
  - fold q. rewrite Ehb. exact Hr1.
  - fold q. rewrite Ehb. exact Hr2.
  - exact Hb.
  - fold q. rewrite Ehb. exact Hband.
  - exact Hres.
  - fold q. rewrite Ehb. exact HW.
  - exists PE, rhoE, nE. split; [exact EM|].
    assert (EM' : mergeB q s n (6 * LpN (q - 1) - 4) (dtsN (q - 1)) = Some (PE, rhoE, nE)).
    { replace (q - 1)%nat with p by (unfold q; lia). exact EM. }
    destruct (mergeB_bOf q s n PE rhoE nE K r EM' Hb Hsn) as (EP & OG & PEe). cbv zeta in OG, PEe.
    fold q in Ehb. rewrite Ehb in OG, PEe. replace (q - 1)%nat with p in OG, PEe by (unfold q; lia).
    split; [exact EP|]. split; [exact OG | exact PEe].
Qed.
