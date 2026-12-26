From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e26_step lin3e32_scal.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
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
Variables (h : nat) (c cr K Rlo : Z).
Hypothesis Hres : ((cr + 255 * c) mod mZ h = 0)%Z.
Hypothesis Hcr0 : (0 <= cr)%Z.
Hypothesis HRlo : (0 <= Rlo)%Z.
Variables UKv Av OGt PEt PE8 : Z.
Local Open Scope Z_scope.
Definition T4 (r : Z) : Z := 256 * reOf cr (256 * reOf cr r + cr) + cr.
End Cyc.
