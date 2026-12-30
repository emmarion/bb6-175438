From L3 Require Import b2_to_d1_level2 d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi e1b_to_e1b_sim8
 e22_to_e57_ev r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3e19_cert lin3e55_off.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d28_dd lin3d24_leftend lin3m2_reent
 lin3m3_reent lin3m3_beven lin3e0_fastphi lin3e19_cert lin3e23_body lin3e23_seq lin3e25_body lin3e55_even lin3e55_off.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Section Chk.
Variables (p : nat) (c : cst) (k : nat) (gA0 gB0 : Z) (Fb : N) (NA NB : Z).
Local Open Scope Z_scope.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Definition GsF : N := Z.to_N (cUA c + zA p c gA0 gB0 k).
Definition G1F (st : Z) : N := Z.to_N (UoN (S (S p)) + st).
Definition mRzF (e : Z) : Z := mReN (S p) (lin3e1b_fastphi2.phiONW2 (S p) (2 * LpF (S p) - 2)) e (6 * LpF p).
Definition eBpF (e : Z) : Z := 4 * zB p c gA0 gB0 (k - 1) + ((mRzF e + 1) - WB p) + cCB c.
Definition GBF (e : Z) : N := Z.to_N (cUB c + eBpF e).
Definition hMzF (e2 : Z) : Z := mmemZ (p - 1) e2 + 1.
Definition Fb2F (st3 : Z) : N := Z.to_N (st3 - lin3m2_rcfg.KdF (p - 1)).
Definition LAZ (KAc : list nat) : side := ls 0inf (dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ KA).
Definition StopZ (KAc : list nat) (R : side) : Q * tape :=
  cfgR (LAZ KAc) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(Z.to_nat (cUA c + zA p c gA0 gB0 k)) *>
     trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Lemma affine_facts (e : Z) :
  (3 <= p)%nat -> (2 <= k)%nat -> 0 <= gA0 -> 0 <= gB0 ->
  cstOK p c = true -> affineTo p c gA0 gB0 k ->
  NB <= WA p - cCA c - 3 * zA p c gA0 gB0 1 ->
  NA <= WB p - cCB c - 3 * zB p c gA0 gB0 0 -> 0 <= mRzF e -> 0 <= eBpF e + cUB c ->
  mRe (S p) e (6 * Lp p) = Z.to_nat (mRzF e) /\
  (forall i, (i < k)%nat -> mOK (S p) (eA p gAn gBn i) (HA p gAn gBn i)) /\
  Z.of_N GsF = (Uout (S p) + eA p gAn gBn k)%Z /\
  (Uout (S p) + eA p gAn gBn k = cUA c + zA p c gA0 gB0 k)%Z /\
  (Z.to_nat NB <= HB p gAn gBn 0)%nat /\
  (forall i, (i < k - 1)%nat -> mOK p (eB p gAn gBn i) (HB p gAn gBn i)) /\
  mOK p (eB p gAn gBn (k - 1)) (S (Z.to_nat (mRzF e))) /\
  Z.of_N (GBF e) = (Uout p + stepm p (eB p gAn gBn (k - 1)) (S (Z.to_nat (mRzF e))))%Z /\
  (Z.to_nat NA <= HA p gAn gBn 0)%nat.
Proof.
  intros Hp3 Hk2 HgA HgB HC HAffB HNB HNA HmR0 HeBp.
  assert (Hp1 : (1 <= p)%nat) by lia.
  pose proof (z_eq p c gA0 gB0 Hp1 HgA HgB HC k HAffB) as HZ.
  destruct (cstOK_ok p c Hp1 HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  assert (EmR : mRe (S p) e (6 * Lp p) = Z.to_nat (mRzF e)).
  { unfold mRe, mRzF. rewrite (phiONW2_fresh (S p)) by lia. rewrite (mReN_eq (S p) e (6 * LpF p)) by lia.
    rewrite LpF_eq, LpN_nat6. reflexivity. }
  destruct (HZ k (le_n k)) as [Ek _].
  destruct (affOK_ok p c gA0 gB0 (k - 1)%nat (HAffB (k - 1)%nat ltac:(lia))) as ((_ & _ & _ & A4) & (B1' & B2' & B3' & _) & _).
  replace (S (k - 1)) with k in A4 by lia.
  destruct (HZ (k - 1)%nat ltac:(lia)) as [_ Ekb].
  assert (EstB : stepm p (eB p gAn gBn (k - 1)) (S (Z.to_nat (mRzF e))) = eBpF e).
  { rewrite stepm_eq, Ekb, ECB. unfold eBpF, WB, muZ. lia. }
  destruct (affine_runs p c gA0 gB0 Hp1 HgA HgB HC k ltac:(lia) HAffB) as (HAm & Br & EA0 & EB0).
  assert (EGs : (Uout (S p) + eA p gAn gBn k = cUA c + zA p c gA0 gB0 k)%Z).
  { rewrite EUA, Ek. reflexivity. }
  assert (HGs : Z.of_N GsF = (Uout (S p) + eA p gAn gBn k)%Z).
  { rewrite EGs. unfold GsF. lia. }
  assert (HNB' : (Z.to_nat NB <= HB p gAn gBn 0)%nat) by lia.
  assert (HBm : forall i, (i < k - 1)%nat -> mOK p (eB p gAn gBn i) (HB p gAn gBn i)).
  { intros i Hi. apply Br. lia. }
  assert (HBs : mOK p (eB p gAn gBn (k - 1)) (S (Z.to_nat (mRzF e)))).
  { unfold mOK. rewrite EstB, Ekb, ETB, EUB. repeat split; try assumption; lia. }
  assert (HGB : Z.of_N (GBF e) = (Uout p + stepm p (eB p gAn gBn (k - 1)) (S (Z.to_nat (mRzF e))))%Z).
  { rewrite EstB, EUB. unfold GBF. lia. }
  assert (HNA' : (Z.to_nat NA <= HA p gAn gBn 0)%nat) by lia.
  exact (conj EmR (conj HAm (conj HGs (conj EGs (conj HNB' (conj HBm (conj HBs (conj HGB HNA')))))))).
Qed.
End Chk.
