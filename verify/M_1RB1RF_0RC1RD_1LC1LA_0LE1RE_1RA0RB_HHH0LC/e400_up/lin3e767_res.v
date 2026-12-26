From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_val lin3e17_valb lin3e22_climb lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e767_window.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem variable_res ent p k0 jw s n G (K r c : Z) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let D0 := (2 * 4 ^ Z.of_nat (S p) - (K + Cw q hb) + Z.of_N (6 * LpN p - 6))%Z in
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Z.of_N (bOf q s) + (6 * Z.of_N (LpN p) - 4 - Z.of_N G) = K - 4 * r)%Z ->
  (0 <= D0 + 4 * r <= 6 * 4 ^ Z.of_nat p)%Z -> (r mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  mwin ent p k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho D0 Hr1 Hr2 HG6 Hb [Hd1 Hd2] Hres HW.
  pose proof (entry_Ev q s (Z.of_N (bOf q s)) 0 Hr1 Hr2 ltac:(clear; lia)) as EE. pose proof (LpN_pos p) as HLp. fold hb rho in EE.
  assert (EpN : Z.of_N (p4 p) = (4 ^ Z.of_nat p)%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (EpN1 : Z.of_N (p4 (S p)) = (4 ^ Z.of_nat (S p))%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (Hpz : (0 < 4 ^ Z.of_nat p)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Epz : (4 ^ Z.of_nat (S p) = 4 * 4 ^ Z.of_nat p)%Z) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  apply (variable_win ent p k0 jw s n G (Z.to_N (D0 + 4 * r)) Hr1 Hr2 HG6).
  - assert (GG : (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N (2 * p4 (S p) - Z.to_N (D0 + 4 * r)))%Z).
    { rewrite EE. revert Hd1 Hd2 Hpz Epz EpN EpN1 Hb HG6 HLp. unfold D0.
      generalize (Cw q hb), (4 ^ Z.of_nat p)%Z, (4 ^ Z.of_nat (S p))%Z, (p4 p), (p4 (S p)), (bOf q s), (LpN p).
      clear. intros. lia. }
    exact GG.
  - revert Hd1 Hd2 EpN. generalize (D0 + 4 * r)%Z, (4 ^ Z.of_nat p)%Z, (p4 p). clear. intros. lia.
  - assert (Hm : (0 < 4 ^ Z.of_nat (S jw))%Z) by (apply Z.pow_pos_nonneg; lia).
    assert (EM : (4 ^ Z.of_nat (S (S jw)) = 4 * 4 ^ Z.of_nat (S jw))%Z) by (rewrite (Nat2Z.inj_succ (S jw)), Z.pow_succ_r by lia; reflexivity).
    assert (EW : Z.to_N (D0 + 4 * r) mod p4 (S (S jw)) = Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))).
    { assert (E1 : ((D0 + 4 * r) mod 4 ^ Z.of_nat (S (S jw)) = (D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))%Z).
      { pose proof (Z.div_mod r (4 ^ Z.of_nat (S jw)) ltac:(lia)) as D. rewrite Hres in D.
        rewrite EM. set (m := (4 ^ Z.of_nat (S jw))%Z) in *. set (t := (r / m)%Z) in *.
        replace (D0 + 4 * r)%Z with (D0 + 4 * c + t * (4 * m))%Z by (rewrite D; ring).
        apply Z.mod_add. clear - Hm. lia. }
      rewrite <- E1. rewrite Z2N.inj_mod by (first [exact Hd1 | rewrite EM; clear - Hm; lia]).
      f_equal. rewrite Z2N.inj_pow by (clear; lia). f_equal; clear; lia. }
    rewrite EW. exact HW.
Qed.
