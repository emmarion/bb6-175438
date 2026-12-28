(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e15_to_e17_bval e27_to_e38_up e28_to_e28_merge e37_to_e127_toti
 e38_to_e239_charge e39_to_e311_floor e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e40_reg.
Import lin3e9_unit lin3e27_merge lin3e28_merge lin3e38_sz lin3e38_lvk lin3e38_lvl lin3e15_ucls lin3e15_cross lin3e40_lvg.
Section RegG.
Variable n : nat.
Hypothesis HR : RegSz n.
Let Hn : (976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Theorem LvG_R cl h c lam kap ent k0 : 2 <= lam -> ClsOb cl -> 0 <= uD cl <= 1000 -> WokG (AP n) cl n h c = true ->
  mwin ent n k0 h (Z.to_N ((12 * Z.of_nat n + 16 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true ->
  LvG cl n h c lam kap (Z.of_N (RloG cl n)) ((4 ^ Z.of_nat n - (12 * Z.of_nat n + 16)) / 4) ent k0 (12 * Z.of_nat n + 16).
Proof.
  intros Hlam HCl HuD HW Hwin.
  pose proof (A_big n HR) as HA. pose proof (L_A n HR) as EL. pose proof (p4_lin n ltac:(clear - Hn; lia)) as HnA.
  pose proof (KR_R n HR) as EK. pose proof (UK_R n HR) as EU. pose proof (AP_R n HR) as EAP. pose proof (OG_R n HR) as HOG.
  set (A := 4 ^ Z.of_nat n) in *. set (D := 12 * Z.of_nat n + 16) in *.
  set (M := (A - D) / 4).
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
    revert HOG HAA. generalize (OGc (S n) (KR n) true), (A * A). intros OG AA HOG HAA. rewrite EK, EU. unfold D in *. clear - EL HOG HAA;lia. }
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
End lin3e40_reg.

Module lin3e38_fin.
Import lin3e12_inv2 lin3e15_ucls lin3e15_inst lin3e28_merge lin3e40_lvg lin3e40_reg lin3e20_zone lin3e27_geo lin3e34_tr lin3e35_kap lin3e38_sz lin3e38_k2
 lin3e38_win.
Definition D02K (ka : nat) : Z := 12 * Z.of_nat (Pnx (PK ka)) + 16.
Definition M2K (ka : nat) : Z := (4 ^ Z.of_nat (Pnx (PK ka)) - (12 * Z.of_nat (Pnx (PK ka)) + 16)) / 4.
Definition lo2K (ka : nat) : Z := Z.of_N (RloG ucfz (Pnx (PK ka))).
Lemma lv2_window ka h k c : (3<=ka)%nat ->
  Wok2 (Pnx (PK ka)) h c=true ->
  mwin false (Pnx (PK ka)) k h
    (Z.to_N ((D02K ka+4*c) mod 4^Z.of_nat (S (S h))))=true ->
  LvG ucfz (Pnx (PK ka)) h c lam2 (kap2K ka) (lo2K ka) (M2K ka) false k (D02K ka).
Proof.
  intros K W T.
  exact (LvG_R _ (regP2 ka K) ucfz h c lam2 (kap2K ka) false k
         ltac:(unfold lam2;lia) ClsOb_cfz ltac:(change (0<=4<=1000);lia)
         (wok2_generic _ _ _ W) T).
Qed.
Theorem lvg2_K ka : (3 <= ka)%nat ->
  LvG ucfz (Pnx (PK ka)) (ka + 5) (c2K ka) lam2 (kap2K ka) (lo2K ka) (M2K ka) false (ka + 5) (D02K ka).
Proof.
  intro K. destruct (paired2 ka K) as [W T].
  exact (lv2_window ka _ _ _ K W T).
Qed.
End lin3e38_fin.
