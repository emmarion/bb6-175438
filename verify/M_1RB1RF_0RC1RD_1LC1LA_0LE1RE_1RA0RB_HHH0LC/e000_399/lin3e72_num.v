From L3 Require lin3d39_inst lin3e0_fastphi lin3e17_law lin3e55_aoff lin3m2_rcfg lin3m3_ovf lin3s2_train.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3d25_window lin3e19_cert lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e35_kap lin3e35_cst lin3m3_reent lin3m3_beven lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e69_stop lin3e69_size lin3e55_chk lin3e70_chk lin3e72_lev.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mul_ge21 a E : 21 <= a -> 0 <= E -> 21 * E <= a * E.
Proof. intros. nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation E := (16 ^ Z.of_nat (kOf l)).
Lemma Hm1 : (1 <= m0)%nat. Proof. lia. Qed.
Lemma lvE_pa : Z.of_nat p = 46 * a + 12 /\ 21 <= a.
Proof.
  split; [exact (lev_pa m0 l Hm1 HN HL)|]. pose proof (LpN_ge21 m0 Hm) as H. pose proof (LpN_eq m0) as EL. unfold aL. lia.
Qed.
Lemma lvE_p3 : (59 <= p)%nat. Proof. destruct lvE_pa. lia. Qed.
Lemma lvE_L : LN_ p = 4 * Lm + 1 /\ LN_ (S p) = 16 * Lm + 5 /\ LN_ (S (S p)) = 64 * Lm + 21 /\ 4 ^ Z.of_nat p = 3 * Lm + 1 /\ 1 <= Lm.
Proof.
  pose proof lvE_p3 as Hp. assert (EL : LN_ p = 4 * Lm + 1).
  { replace p with (S (p - 1)) at 1 by lia. apply LN_S. }
  rewrite !LN_S, EL. pose proof (lin3e17_law.LpN_Z (p - 1)) as E4. replace (S (p - 1)) with p in E4 by lia.
  pose proof (LpN_pos (p - 1)). unfold LN_ in *. repeat split; lia.
Qed.
Lemma lvE_La : 15 * Z.of_nat p <= Lm.
Proof. pose proof lvE_p3 as Hp. pose proof (LpN_16 (p - 1) ltac:(lia)). pose proof (LpN_lin (p - 1)). unfold LN_. lia. Qed.
Theorem cstE :
  UoN (p - 1) = 6 * Lm - 2 /\ UoN p = 24 * Lm + 4 /\ UoN (S p) = 96 * Lm + 24 /\ UoN (S (S p)) = 384 * Lm + 120 /\
  lin3d39_inst.betaN (S p) = - 9 * Z.of_nat p - 10 /\ lin3d39_inst.cAN (p - 1) = 9 * Z.of_nat p + 2 /\
  lin3d39_inst.cAN (S (S p)) = 9 * Z.of_nat p + 26 /\ TN (S (S p)) = 3 * Z.of_nat p + 8 /\ TN (p - 1) = 3 * Z.of_nat p /\
  lin3s2_train.pw2 (p - 1) = 6 * Lm + 2 /\ lin3s2_train.pw2 (S (S p)) = 384 * Lm + 128 /\
  lin3m2_rcfg.KturnF (p - 1) = 6 * Lm - 2 /\ KdmE p = 2 * Lm - 3 * Z.of_nat p + 4 /\
  lin3m2_rcfg.c1F (S p) = 3 * Z.of_nat p + 6 /\ (forall e, mRzF p e = 24 * Lm - 45 * Z.of_nat p - 55 - 15 * e).
Proof.
  pose proof lvE_p3 as Hp. destruct lvE_L as (L0 & L1 & L2 & _).
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HN HL)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _).
  rewrite (UoN_k (p - 1)), (UoN_k p), (UoN_k (S p)), (UoN_k (S (S p))) by lia.
  rewrite betaN_k, !cAN_k, !TN_k, !pw2_k, KturnF_k. unfold KdmE. rewrite (KdC_k (p - 1)) by lia. rewrite c1F_k.
  replace (S (p - 1)) with p by lia. rewrite A1, A2, A3, A4, A5, A6, A7, A8, L0, L1, L2.
  repeat split; try lia. intro e. rewrite (mRzF_k p e) by lia. rewrite A5, L0. lia.
Qed.
Theorem z15 : 15 * z = - 1392 * E - 90 * Lm - 2310 * a - 708 /\ 64 * ((3 * a + 1) * E) = 3 * Lm + 1 /\ 1 <= E /\ 4096 * E <= 3 * Lm + 1.
Proof.
  destruct (z_closed m0 l Hm1 HN HL k) as [A1 _]. destruct (pw_k m0 l Hm1 HN HL) as [_ Pe]. specialize (Pe He).
  destruct lvE_L as (L0 & _). destruct lvE_pa as [_ A21]. rewrite L0 in Pe.
  assert (E1 : 1 <= E) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (EE := E) in *. set (ae := a * EE) in *.
  replace ((3 * a + 1) * EE) with (3 * ae + EE) in * by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * EE) with (- 3312 * EE - 5760 * ae) in A1 by (unfold ae; ring).
  assert (AE : 21 * EE <= ae) by (unfold ae; apply mul_ge21; lia).
  clearbody EE ae. repeat split; lia.
Qed.
Lemma z_bd : - 61 * Lm - 1540 * a - 480 <= 10 * z /\ z <= - 6 * Lm - 154 * a - 140.
Proof. destruct z15 as (Z1 & _ & E1 & E2). destruct lvE_L as (_ & _ & _ & _ & HL1). lia. Qed.
Lemma z_even : Z.even z = true.
Proof. exact (proj1 (lin3e69_seq.z_even m0 l Hm1 HN HL k)). Qed.
Theorem eE_val : eE p c k gA gB = z /\ Z.of_N (GsF p c k gA gB) = 96 * Lm + 24 + z.
Proof.
  destruct (levC m0 l Hm1 HN HL) as (EUA & _). destruct cstE as (_ & _ & U1 & _). destruct lvE_L as (L0 & _).
  destruct z_bd as [Z0 Z1]. pose proof lvE_La as La. destruct lvE_pa as [Pa _]. unfold eE, GsF. rewrite EUA, U1, L0. lia.
Qed.
Lemma zB_pred : 4 * zB p c gA gB (k - 1) = - 234 - 770 * a - 96 * Lm - 24 - z.
Proof.
  pose proof (kOf_ge2 m0 l Hm1 HN HL) as Hk. destruct (z_closed m0 l Hm1 HN HL (k - 1)) as [A1 B1].
  destruct (z_closed m0 l Hm1 HN HL k) as [A2 _]. destruct lvE_L as (L0 & _).
  replace (Z.of_nat k) with (Z.succ (Z.of_nat (k - 1))) in A2 by lia. rewrite Z.pow_succ_r in A2 by lia.
  rewrite B1, L0. set (EE := 16 ^ Z.of_nat (k - 1)) in *. set (ae := a * EE) in *.
  replace (- (3312 + 5760 * a) * EE) with (- 3312 * EE - 5760 * ae) in A1 by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * (16 * EE)) with (- 52992 * EE - 92160 * ae) in A2 by (unfold ae; ring).
  set (z1 := zA p c gA gB (k - 1)) in *. set (zz := z) in *. clearbody EE ae z1 zz. lia.
Qed.
Theorem numE :
  mRE p c k gA gB = 24 * Lm - 2070 * a - 595 - 15 * z /\
  eBpF p c k gA gB (eE p c k gA gB) = - 16 * z - 96 * Lm - 2426 * a - 738 /\
  e2E p c k gA gB = - 16 * z - 102 * Lm - 2426 * a - 736 /\
  Z.of_N (hME p c k gA gB) = 48 * z + 312 * Lm + 6864 * a + 2100 /\
  (forall h, st3E p c k gA gB h = - 64 * z - 414 * Lm - 9290 * a - 2836 + Z.of_N h) /\
  st2E p c k gA gB = 64 * z + 24 * Lm + 8934 * a + 2602 /\
  Z.of_N (G2E p c k gA gB) = 64 * z + 408 * Lm + 8934 * a + 2722 /\
  KdmE p = 2 * Lm - 138 * a - 32.
Proof.
  destruct cstE as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0 & W0 & W3 & KT & KD & C1 & MR).
  destruct eE_val as [EE EG]. destruct lvE_pa as [Pa A21]. destruct lvE_L as (L0 & L1 & L2 & F4 & HL1).
  destruct (levC m0 l Hm1 HN HL) as (EUA & EUB & ECA & ECB & _ & _ & _ & EWA & EWB).
  destruct z_bd as [Z0 Z1]. pose proof zB_pred as ZB. pose proof lvE_La as La.
  assert (M1 : mRE p c k gA gB = 24 * Lm - 2070 * a - 595 - 15 * z) by (unfold mRE; rewrite MR, EE; lia).
  assert (M2 : eBpF p c k gA gB (eE p c k gA gB) = - 16 * z - 96 * Lm - 2426 * a - 738).
  { unfold eBpF. rewrite MR, EE, ECB, EWB, L0. lia. }
  assert (M3 : e2E p c k gA gB = - 16 * z - 102 * Lm - 2426 * a - 736).
  { unfold e2E, GBE, GBF. rewrite M2, EUB, U1, KT, L0. lia. }
  assert (M4 : Z.of_N (hME p c k gA gB) = 48 * z + 312 * Lm + 6864 * a + 2100).
  { unfold hME, hMzF, mmemZ. rewrite M3, W0, C0. lia. }
  assert (M5 : forall h, st3E p c k gA gB h = - 64 * z - 414 * Lm - 9290 * a - 2836 + Z.of_N h).
  { intro h. unfold st3E, lin3s2_train.stepZ. rewrite M3, W0, C0. lia. }
  assert (M6 : st2E p c k gA gB = 64 * z + 24 * Lm + 8934 * a + 2602).
  { unfold st2E, lin3s2_train.stepZ, cstepN. rewrite M4, EE, B1, W3, C3, N2Z.inj_mul, LpF_Z, L0. change (Z.of_N 6) with 6. lia. }
  repeat split; try assumption; try lia.
  unfold G2E, G1F. rewrite M6, U3. lia.
Qed.
Local Notation M2 := (S (S (lp l))).
Local Notation G2 := (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation EV := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Theorem frE : Ev (frW M2) = 192 * Lm - 138 * a + 10 /\ Z.of_N (lin3s7_blk.cellsW (frW M2)) = Z.of_nat p + 4.
Proof.
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HN HL)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & _ & _ & _ & EF).
  destruct lvE_L as (_ & _ & _ & F4 & _). pose proof (lev_a4 m0 l Hm1 HN HL) as A4.
  unfold frW. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. split.
  - rewrite EF, <- A4. replace (Z.of_nat (p + 3)) with (Z.of_nat p + 3) by lia. rewrite Z.pow_add_r, F4 by lia. change (4 ^ 3) with 64. lia.
  - exact A8.
Qed.
Theorem tailE :
  (T0F M2 G2 mod 4 =? 0) = false /\
  T0F M2 G2 = - 64 * z - 216 * Lm - 9072 * a - 2710 /\
  tq (tailF M2 p G2) = (p - 1)%nat /\ tM (tailF M2 p G2) = S M2 /\
  tT (tailF M2 p G2) = - 256 * z - 870 * Lm - 36288 * a - 10842 /\
  Z.of_N (tG (tailF M2 p G2)) = 6 * Lm - 4 /\
  tS (tailF M2 p G2) = 64 * z + 408 * Lm + 8980 * a + 2744.
Proof.
  destruct frE as [EF EC]. destruct numE as (_ & _ & _ & _ & _ & _ & EG & _). destruct lvE_pa as [Pa A21].
  destruct lvE_L as (_ & _ & _ & _ & HL1). destruct z_bd as [Z0 Z1]. pose proof lvE_La as La.
  assert (ET : T0F M2 G2 = - 64 * z - 216 * Lm - 9072 * a - 2710) by (unfold T0F; rewrite EF; lia).
  assert (EM : (T0F M2 G2 mod 4 =? 0) = false).
  { apply Z.eqb_neq. rewrite ET.
    replace (- 64 * z - 216 * Lm - 9072 * a - 2710) with (2 + (- 16 * z - 54 * Lm - 2268 * a - 678) * 4) by ring.
    rewrite Z_mod_plus_full. discriminate. }
  split; [exact EM|]. split; [exact ET|]. unfold tailF. cbv zeta. rewrite EM. cbn [tq tM tT tG tS].
  rewrite EF, EC. assert (EQ : Z.of_N (lin3e0_fastphi.LpF (p - 1)) = Lm) by apply LpF_Z.
  repeat split; lia.
Qed.
Lemma qKz_p : qKz (p - 1 - 1) = 2 * Lm - 92 * a - 30.
Proof.
  destruct lvE_pa as [Pa _]. destruct lvE_L as (_ & _ & _ & F4 & _). pose proof lvE_p3 as Hp. unfold qKz.
  replace (S (S (p - 1 - 1))) with p by lia. rewrite F4.
  replace (2 * (3 * Lm + 1) - 32 - 6 * Z.of_nat (p - 1 - 1)) with ((2 * Lm - 92 * a - 30) * 3) by lia.
  apply Z.div_mul. lia.
Qed.
Lemma mul_le_1000 x y : 0 <= x -> y <= 1000 * x -> x * y <= 1000 * (x * x).
Proof. intros. nia. Qed.
Lemma EvE_bd : Lm <= EV /\ EV <= 30736 * 16 ^ Z.of_nat p.
Proof.
  destruct tailE as (_ & _ & Eq & EMt & ETt & _). destruct lvE_L as (_ & _ & _ & F4 & HL1). pose proof lvE_p3 as Hp.
  destruct z_bd as [Z0 Z1]. destruct lvE_pa as [Pa A21]. pose proof lvE_La as La.
  unfold EvEF. cbv zeta. rewrite Eq, EMt, ETt. unfold lin3e55_aoff.EvEo.
  replace (Z.of_nat (S M2 + (p - 1) - 2)) with (2 * Z.of_nat (p - 1) + 2) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (4 ^ 2) with 16.
  replace (Z.of_nat p) with (Z.succ (Z.of_nat (p - 1))) in F4 |- * by lia. rewrite !Z.pow_succ_r in F4 |- * by lia.
  rewrite pow4_sq. set (P4 := 4 ^ Z.of_nat (p - 1)) in *.
  assert (HP : 1 <= P4) by (unfold P4; apply (Z.pow_le_mono_r 4 0); lia).
  pose proof (mul_le_1000 P4 (- 256 * z - 870 * Lm - 36288 * a - 10842) ltac:(lia) ltac:(lia)) as HM.
  assert (HU0 : 0 <= P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842)) by (apply Z.mul_nonneg_nonneg; lia).
  replace (480 * P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842)) with (480 * (P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842))) by ring.
  set (U := P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842)) in *. assert (HQ : P4 <= P4 * P4) by nia.
  set (QQ := P4 * P4) in *. clearbody U QQ. split.
  - apply Z.div_le_lower_bound; lia.
  - apply Z.div_le_upper_bound; lia.
Qed.
Theorem aE_val :
  aE p c k gA gB = EV + 64 * z + 416 * Lm + 9072 * a + 2784 /\
  lifeF M2 p G2 = EV + 276 * a + 88 /\ Z.of_nat (lin3m3_ovf.cOvN (M2 + p + 3)) = 4 /\ Z.of_nat (debc (2 * p + 4)) = 4.
Proof.
  destruct tailE as (_ & _ & Eq & EMt & ETt & EGt & ESt). destruct lvE_pa as [Pa A21]. pose proof qKz_p as EK.
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HN HL)) as (_ & _ & _ & _ & _ & _ & _ & _ & A9 & _ & A11 & A12 & _).
  split; [|split; [|split]].
  - unfold aE, aF. cbv zeta. rewrite Eq, ESt, EGt, EK. lia.
  - unfold lifeF. replace (M2 + p + 3)%nat with (S (2 * p + 4)) by lia. rewrite cells0_k, A9. lia.
  - replace (M2 + p + 3)%nat with (S (2 * p + 4)) by lia. rewrite cOv_k. replace (S (2 * p + 4)) with (2 * p + 5)%nat by lia. rewrite A11, A9. lia.
  - rewrite A12. reflexivity.
Qed.
End Real.
