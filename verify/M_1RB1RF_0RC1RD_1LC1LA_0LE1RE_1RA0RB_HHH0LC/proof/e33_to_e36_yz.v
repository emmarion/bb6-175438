(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e26_to_e485_digits e27_to_xv8_fall.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e33_lean.
Import List lin3e9_inv lin3e26_step lin3e32_scal.
Section YzF.
Variables cr K UKv Av OGt PEt PE8 : Z.
Local Open Scope Z_scope.
Definition YzF (u : Z) : Z :=
  Av * reOf cr (reOf cr (256 * u + cr)) + PEt
  - ((Av + 1) * reOf cr u + OGt - 4 - K + 4 * reOf cr (256 * u + cr) - UKv - 4) + PE8.
Lemma YzF_aff u : YzF u = YzF 0 + (YzF 1 - YzF 0) * u.
Proof. unfold YzF. rewrite !reOf_val. ring. Qed.
Lemma YzF_mono u u' : 0 <= YzF 1 - YzF 0 -> u <= u' -> YzF u <= YzF u'.
Proof.
  intros Ha Hu. rewrite (YzF_aff u), (YzF_aff u'). set (a := YzF 1 - YzF 0) in *. clearbody a.
  assert (a * u <= a * u') by (apply Z.mul_le_mono_nonneg_l; assumption). lia.
Qed.
End YzF.
Section Cyc.
Variable (cr:Z).
Local Open Scope Z_scope.
Definition T4 (r : Z) : Z := 256 * reOf cr (256 * reOf cr r + cr) + cr.
End Cyc.
End lin3e33_lean.

Module lin3e36_yz.
Import lin3e26_step lin3e32_scal lin3e33_lean.
Local Open Scope Z_scope.
Lemma YzF_slope cr K UKv Av OGt PEt PE8 :
  YzF cr K UKv Av OGt PEt PE8 1 - YzF cr K UKv Av OGt PEt PE8 0 = 1021 * (261375 * Av - 1025).
Proof. unfold YzF. rewrite !reOf_val. ring. Qed.
Theorem aY_gen cr K UKv Av OGt PEt PE8 : 1 <= Av -> 0 <= YzF cr K UKv Av OGt PEt PE8 1 - YzF cr K UKv Av OGt PEt PE8 0.
Proof. intro H. rewrite YzF_slope. lia. Qed.
Theorem YzF_fix cr K UKv Av OGt PEt PE8 m c : 0 < m -> (cr + 255 * c) mod m = 0 -> Av mod m = 0 ->
  YzF cr K UKv Av OGt PEt PE8 c mod m = (PEt + PE8 - OGt + K + UKv + 8 - 5 * c) mod m.
Proof.
  intros Hm Ht HA.
  pose proof (Z.div_mod (cr + 255 * c) m ltac:(lia)) as Dt. rewrite Ht, Z.add_0_r in Dt.
  pose proof (Z.div_mod Av m ltac:(lia)) as DA. rewrite HA, Z.add_0_r in DA.
  set (t := (cr + 255 * c) / m) in *. set (a := Av / m) in *.
  assert (E : YzF cr K UKv Av OGt PEt PE8 c =
              PEt + PE8 - OGt + K + UKv + 8 - 5 * c
              + (a * (reOf cr (reOf cr (256 * c + cr)) - reOf cr c) - 4104 * t) * m).
  { unfold YzF. rewrite !reOf_val.
    replace ((a * (1021 * (1021 * (256 * c + cr) + 4 * cr) + 4 * cr - (1021 * c + 4 * cr)) - 4104 * t) * m)
      with ((m * a) * (1021 * (1021 * (256 * c + cr) + 4 * cr) + 4 * cr - (1021 * c + 4 * cr)) - 4104 * (m * t)) by ring.
    rewrite <- DA, <- Dt. ring. }
  rewrite E. apply Z_mod_plus_full.
Qed.
Lemma Av_pos P : 1 <= 128 * 4 ^ Z.of_nat P.
Proof. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia. Qed.
End lin3e36_yz.
