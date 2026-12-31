From L3 Require Import d18_to_d26_hand d25_to_s5_absorb d27_to_s14_ffast e22_to_e57_ev.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3e55_off.
Import lin3k_phi lin3d25_comp lin3d25_train lin3m2_reent lin3m3_beven lin3e23_body lin3e23_seq.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Unset Lia Cache.
Unset Nia Cache.
Section Chk.
Variables (p : nat) (k : nat) (gA0 gB0 : Z) (Fb : N) (NA : Z).
Local Open Scope Z_scope.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Definition G1F (st : Z) : N := Z.to_N (Uout (S (S p)) + st).
Definition mRzF (e : Z) : Z := mReZ (S p) e (6 * Lp p).
Definition eBpF (e : Z) : Z := 4 * zB p gA0 gB0 (k - 1) + ((mRzF e + 1) - WB p) + cAC p.
Definition GBF (e : Z) : N := Z.to_N (UoutC p + eBpF e).
Definition hMzF (e2 : Z) : Z := mmemZ (p - 1) e2 + 1.
Definition Fb2F (st3 : Z) : N := Z.to_N (st3 - lin3d27_death.Kd (p - 1)).
Lemma affine_facts (e : Z) :
  (3 <= p)%nat -> (2 <= k)%nat -> 0 <= gA0 -> 0 <= gB0 ->
  affineTo p gA0 gB0 k ->
  NA <= WB p - cAC p - 3 * zB p gA0 gB0 0 -> 0 <= mRzF e -> 0 <= eBpF e + UoutC p ->
  (forall i, (i < k)%nat -> mOK (S p) (eA p gAn gBn i) (HA p gAn gBn i)) /\
  GsF p k gA0 gB0 = visG p gAn gBn k /\
  (forall i, (i < k)%nat -> mOK p (eB p gAn gBn i) (HB p gAn gBn i)) /\
  Z.of_N (GBF e) = (Uout p + eT p gAn gBn k (S (Z.to_nat (mRzF e))))%Z /\
  (Z.to_nat NA <= HA p gAn gBn 0)%nat.
Proof.
  intros Hp3 Hk2 HgA HgB HAffB HNA HmR0 HeBp.
  assert (Hp1 : (1 <= p)%nat) by lia.
  pose proof (z_eq p gA0 gB0 Hp1 HgA HgB k HAffB) as HZ.
  destruct (consts (S p) ltac:(lia)) as (EUA & _). destruct (consts p ltac:(lia)) as (EUB & ECB & _).
  destruct (HZ k (le_n k)) as [Ek _].
  destruct (HZ (k - 1)%nat ltac:(lia)) as [_ Ekb].
  assert (EstB : eT p gAn gBn k (S (Z.to_nat (mRzF e))) = eBpF e).
  { replace k with (S (k - 1)) at 1 by lia. rewrite eT_S, stepm_eq, Ekb, ECB. unfold eBpF, WB, muZ. lia. }
  destruct (affine_runs p gA0 gB0 Hp1 HgA HgB k ltac:(lia) HAffB) as (HAm & Br & EA0).
  split; [exact HAm|]. split; [unfold GsF, visG; rewrite EUA, Ek; reflexivity|]. split; [exact Br|].
  split; [rewrite EstB, EUB; unfold GBF; lia|lia].
Qed.
End Chk.
