From L3 Require Import e27_to_e28_merge e30_to_e40_chk.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62.
From L3 Require lin3e9_unit lin3e15_ucls lin3e15_cross.
Import lin3e9_unit lin3e27_merge lin3e28_merge lin3e38_sz lin3e38_lvk lin3e38_lvl lin3e15_ucls lin3e15_cross lin3e40_lvg.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma uOK_ub cl : uOK cl = true -> (ub cl <= 3)%N.
Proof.
  unfold uOK. intro H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
  apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. apply N.ltb_lt in H. lia.
Qed.
Section RegG.
Variable n : nat.
Hypothesis HR : RegSz n.
Let Hn : (976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Theorem LvG_R cl h c lam kap ent k0 : 2 <= lam -> ClsOb cl -> 0 <= uD cl <= 1000 -> WokG (AP n) cl n h c = true ->
  mwin ent n k0 h (Z.to_N ((12 * Z.of_nat n + 16 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true ->
  LvG cl n h c lam kap (Z.of_N (RloG cl n)) ((4 ^ Z.of_nat n - (12 * Z.of_nat n + 16)) / 4) ent k0 (12 * Z.of_nat n + 16).
Proof.
  intros Hlam HCl HuD HW Hwin.
  pose proof (uOK_ub cl (proj1 HCl)) as Hub.
  pose proof (A_big n HR) as HA. pose proof (L_A n HR) as EL. pose proof (p4_lin n ltac:(clear - Hn; lia)) as HnA.
  pose proof (KR_R n HR) as EK. pose proof (UK_R n HR) as EU. pose proof (AP_R n HR) as EAP. pose proof (OG_R n HR) as HOG.
  set (A := 4 ^ Z.of_nat n) in *. set (D := 12 * Z.of_nat n + 16) in *.
  set (M := (A - D) / 4).
  assert (HM1 : 4 * M <= A - D) by (unfold M; apply Z.mul_div_le; lia).
  assert (HM0 : 0 <= M) by (unfold M; apply Z.div_pos; unfold D; (clear - A D EL HA HnA;lia)).
  assert (ES : 4 ^ Z.of_nat (S n) = 4 * A) by (unfold A; rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  unfold LvG. fold A. fold D.
  split; [clear - Hn; lia|]. split; [exact Hlam|]. split; [exact HCl|]. split; [clear; lia|].
  split.
  { apply (LandOb_W cl n h c); [exact HW|clear; lia|].
    intros r [Hr1 Hr2]. unfold RangeZG. rewrite EAP, ES. unfold RloG in *. unfold D in *. clear - A EL HA Hn Hr1 Hr2 HuD M;lia. }
  split.
  { intros r [Hr1 Hr2]. rewrite EK. unfold RloG in *. unfold D in *. clear - A EL HA Hn Hr2 M;lia. }
  split.
  { unfold D. symmetry. exact (D0_R n HR). }
  split; [exact Hwin|]. split.
  { unfold D, A. exact (hhbc_R n HR). }
  split; [unfold D; (clear - D Hn;lia)|]. split; [lia|]. split.
  { assert (HAA : 1000000 * A <= A * A) by (apply Z.mul_le_mono_nonneg_r; lia).
    revert HOG HAA. generalize (OGc (S n) (KR n) true), (A * A). intros OG AA HOG HAA. rewrite EK, EU. unfold D in *. lia. }
  split; [rewrite EK, EU; unfold D in *; lia|]. split; [rewrite EU; unfold D in *; lia|].
  rewrite lin3e0_fastphi.LpF_eq. unfold D in *. clear - A EL HA Hn;lia.
Qed.
End RegG.
Theorem lvg_PL cl ka i h c lam kap ent k0 : (3 <= ka)%nat -> 2 <= lam -> ClsOb cl -> 0 <= uD cl <= 1000 ->
  WokG (AP (PL ka i)) cl (PL ka i) h c = true ->
  mwin ent (PL ka i) k0 h (Z.to_N ((12 * Z.of_nat (PL ka i) + 16 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true ->
  LvG cl (PL ka i) h c lam kap (Z.of_N (RloG cl (PL ka i))) ((4 ^ Z.of_nat (PL ka i) - (12 * Z.of_nat (PL ka i) + 16)) / 4) ent k0
      (12 * Z.of_nat (PL ka i) + 16).
Proof. intros Hk. exact (LvG_R (PL ka i) (regPL ka i Hk) cl h c lam kap ent k0). Qed.
