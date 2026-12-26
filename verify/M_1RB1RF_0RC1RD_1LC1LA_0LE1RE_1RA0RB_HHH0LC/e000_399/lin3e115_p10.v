From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_resK lin3e9_inv lin3e35_wok lin3e26_step.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e28_cert lin3e32_scal lin3e33_lean lin3e33_l2 lin3e37_winc lin3e37_lean.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section P10.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P := (PK ka).
Notation cr := (crK ka).
Let HP : (1 <= P)%nat. Proof. unfold PK. lia. Qed.
Lemma yz1_win (rb rc : Z) : rb mod mZ (hK ka) = clK ka -> rc mod mZ (hK ka) = clK ka ->
  let Yz := AvK ka * reOf cr rc + PEK ka - ((AvK ka + 1) * rb + OGK ka - 4 - KKv ka + 4 * rc - UKKv ka - 4) + PE8K ka in
  0 <= Yz ->
  winC (2 * S P + 2) (ka + 4) (ka + 4) 0 (Z.to_N Yz mod 4 ^ N.of_nat (S (ka + 4))) = true.
Proof.
  intros Hb Hc Yz HY0.
  pose proof (res_K ka Hk) as Hres. pose proof (mZ_pos (hK ka)) as HM.
  assert (Hcc : clK ka mod mZ (hK ka) = clK ka) by (rewrite <- Hb; apply Z.mod_mod; lia).
  pose proof (class_re (hK ka) (clK ka) cr Hres _ Hcc) as Hb0.
  assert (Hc1 : (256 * clK ka + cr) mod mZ (hK ka) = clK ka).
  { replace (256 * clK ka + cr) with (clK ka + (cr + 255 * clK ka)) by ring.
    rewrite Z.add_mod by lia. rewrite Hres, Z.add_0_r, Z.mod_mod by lia. exact Hcc. }
  pose proof (class_re (hK ka) (clK ka) cr Hres _ Hc1) as Hc0.
  set (rb0 := reOf cr (clK ka)) in *. set (rc0 := reOf cr (256 * clK ka + cr)) in *.
  destruct (mj_mZ ka Hk) as [w Ew].
  set (m := 4 ^ Z.of_nat (S (ka + 4))) in *.
  assert (Hm : 0 < m) by (unfold m; apply Z.pow_pos_nonneg; lia).
  assert (D1 : exists t, rb - rb0 = t * m).
  { exists ((rb / mZ (hK ka) - rb0 / mZ (hK ka)) * w).
    pose proof (Z.div_mod rb (mZ (hK ka)) ltac:(lia)) as E1. pose proof (Z.div_mod rb0 (mZ (hK ka)) ltac:(lia)) as E2.
    rewrite Hb in E1. rewrite Hb0 in E2. rewrite Ew in E1 at 1. rewrite Ew in E2 at 1.
    revert E1 E2. generalize (rb / mZ (hK ka)), (rb0 / mZ (hK ka)). intros. nia. }
  assert (D2 : exists t, rc - rc0 = t * m).
  { exists ((rc / mZ (hK ka) - rc0 / mZ (hK ka)) * w).
    pose proof (Z.div_mod rc (mZ (hK ka)) ltac:(lia)) as E1. pose proof (Z.div_mod rc0 (mZ (hK ka)) ltac:(lia)) as E2.
    rewrite Hc in E1. rewrite Hc0 in E2. rewrite Ew in E1 at 1. rewrite Ew in E2 at 1.
    revert E1 E2. generalize (rc / mZ (hK ka)), (rc0 / mZ (hK ka)). intros. nia. }
  destruct D1 as [t1 D1]. destruct D2 as [t2 D2].
  assert (EQ : Yz = YzFK ka (clK ka) + (AvK ka * 1021 * t2 - (AvK ka + 1) * t1 - 4 * t2) * m).
  { unfold Yz, YzF. fold rb0 rc0. rewrite !reOf_val.
    replace rb with (rb0 + t1 * m) by lia. replace rc with (rc0 + t2 * m) by lia. ring. }
  rewrite (to_N_mod _ (ka + 4) HY0). change (mZ (ka + 4)) with m.
  rewrite EQ, Z_mod_plus_full. exact (winC_K ka Hk).
Qed.
End P10.
