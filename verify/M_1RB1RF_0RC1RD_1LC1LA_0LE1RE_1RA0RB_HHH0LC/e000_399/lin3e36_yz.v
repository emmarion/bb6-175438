From BusyCoq Require Import Individual62.
From L3 Require Import lin3e26_step lin3e32_scal lin3e33_lean.
From Coq Require Import Lia ZArith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
