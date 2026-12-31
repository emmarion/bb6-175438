(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d20_to_d32_climb.
From L3 Require Import d18_to_d26_hand.
From L3 Require Import e22_aend_to_aend c3_to_d16_seeds d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e15_to_e17_bval e22_to_e57_ev
 e25_to_e67_next e35_to_e702_origin e63_to_e72_lev e68_to_e70_alg e70_to_e84_gen.
From L3 Require lin3e55_off.
Unset Lia Cache. Unset Nia Cache.

Module lin3e72_word.
Import lin3d18_frame.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Lemma p16_NZ n : Z.of_N (16 ^ N.of_nat n) = 16 ^ Z.of_nat n.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
End lin3e72_word.

Module lin3e72_num.
Import lin3d16_comp lin3d25_comp lin3e70_step lin3b1_jump lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step
 lin3e69_lci lin3e69_seq lin3e35_kap lin3e35_cst lin3m3_beven lin3e55_off lin3e69_stop lin3e69_size lin3e55_chk lin3e70_chk lin3e72_lev.
Local Open Scope Z_scope.
Lemma mul_ge21 a E : 21 <= a -> 0 <= E -> 21 * E <= a * E.
Proof. intros. nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation E := (16 ^ Z.of_nat (kOf l)).
Lemma Hm1 : (1 <= m0)%nat. Proof. lia. Qed.
Lemma lvE_pa : Z.of_nat p = 46 * a + 12 /\ 21 <= a.
Proof.
  split; [exact (lev_pa m0 l Hm1 HL)|]. pose proof (LpN_ge21 m0 Hm) as H. pose proof (LpN_eq m0) as EL. unfold aL. lia.
Qed.
Lemma lvE_p3 : (59 <= p)%nat. Proof. destruct lvE_pa. lia. Qed.
Lemma lvE_L : LN_ p = 4 * Lm + 1 /\ LN_ (S p) = 16 * Lm + 5 /\ LN_ (S (S p)) = 64 * Lm + 21 /\ 4 ^ Z.of_nat p = 3 * Lm + 1 /\ 1 <= Lm.
Proof.
  pose proof lvE_p3 as Hp. assert (EL : LN_ p = 4 * Lm + 1).
  { replace p with (S (p - 1)) at 1 by lia. apply LN_S. }
  rewrite !LN_S, EL. pose proof (lin3e17_law.LpN_Z (p - 1)) as E4. replace (S (p - 1)) with p in E4 by lia.
  pose proof (LpN_pos (p - 1)). unfold LN_ in *. repeat split; lia.
Qed.
Lemma lvE_La : 60 * Z.of_nat p <= Lm.
Proof. destruct lvE_pa as [Pa A]. pose proof (LpN_lin (p - 3)). unfold LN_. replace (p - 1)%nat with (S (S (p - 3))) by lia. rewrite !lin3s7_blk.LpN_S. lia. Qed.
Theorem cstE :
  Uout (p - 1) = 6 * Lm - 2 /\ Uout p = 24 * Lm + 4 /\ Uout (S p) = 96 * Lm + 24 /\ Uout (S (S p)) = 384 * Lm + 120 /\
  lin3d14_kappa.beta (S p) = - 9 * Z.of_nat p - 10 /\ lin3d25_comp.cA (p - 1) = 9 * Z.of_nat p + 2 /\
  lin3d25_comp.cA (S (S p)) = 9 * Z.of_nat p + 26 /\ Tthr (S (S p)) = 3 * Z.of_nat p + 8 /\ Tthr (p - 1) = 3 * Z.of_nat p /\
  lin3s2_train.pw2 (p - 1) = 6 * Lm + 2 /\ lin3s2_train.pw2 (S (S p)) = 384 * Lm + 128 /\
  lin3d25_train.Kturn (p - 1) = 6 * Lm - 2 /\ KdmE p = 2 * Lm - 3 * Z.of_nat p + 4 /\
  (forall e, mRzF p e = 24 * Lm - 45 * Z.of_nat p - 55 - 15 * e).
Proof.
  pose proof lvE_p3 as Hp. destruct lvE_L as (L0 & L1 & L2 & _).
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HL)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _).
  rewrite (Uout_k (p - 1)), (Uout_k p), (Uout_k (S p)), (Uout_k (S (S p))) by lia.
  rewrite beta_k, !cA_k, !Tthr_k, !pw2_k, Kturn_k. unfold KdmE. rewrite Kd_k.
  replace (S (p - 1)) with p by lia. rewrite A1, A2, A3, A4, A5, A6, A7, A8, L0, L1, L2.
  repeat split; try lia. intro e. rewrite (mRzF_k p e) by lia. rewrite A5, L0. lia.
Qed.
Theorem z15 : 15 * z = - 1392 * E - 90 * Lm - 2310 * a - 708 /\ 64 * ((3 * a + 1) * E) = 3 * Lm + 1 /\ 1 <= E /\ 4096 * E <= 3 * Lm + 1.
Proof.
  destruct (z_closed m0 l Hm1 HL k) as [A1 _]. destruct (pw_k m0 l Hm1 HL) as [_ Pe]. specialize (Pe He).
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
Theorem eE_val : eE p k gA gB = z /\ Z.of_N (GsF p k gA gB) = 96 * Lm + 24 + z.
Proof.
  destruct (levC m0 l Hm1 HL) as (EUA & _). destruct cstE as (_ & _ & U1 & _). destruct lvE_L as (L0 & _).
  destruct z_bd as [Z0 Z1]. pose proof lvE_La as La. destruct lvE_pa as [Pa _]. unfold eE, GsF. rewrite EUA, U1, L0. lia.
Qed.
Lemma zB_pred : 4 * zB p gA gB (k - 1) = - 234 - 770 * a - 96 * Lm - 24 - z.
Proof.
  pose proof (kOf_ge2 m0 l Hm1 HL) as Hk. destruct (z_closed m0 l Hm1 HL (k - 1)) as [A1 B1].
  destruct (z_closed m0 l Hm1 HL k) as [A2 _]. destruct lvE_L as (L0 & _).
  replace (Z.of_nat k) with (Z.succ (Z.of_nat (k - 1))) in A2 by lia. rewrite Z.pow_succ_r in A2 by lia.
  rewrite B1, L0. set (EE := 16 ^ Z.of_nat (k - 1)) in *. set (ae := a * EE) in *.
  replace (- (3312 + 5760 * a) * EE) with (- 3312 * EE - 5760 * ae) in A1 by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * (16 * EE)) with (- 52992 * EE - 92160 * ae) in A2 by (unfold ae; ring).
  set (z1 := zA p gA gB (k - 1)) in *. set (zz := z) in *. clearbody EE ae z1 zz. lia.
Qed.
Theorem numE :
  mRE p k gA gB = 24 * Lm - 2070 * a - 595 - 15 * z /\
  eBpF p k gA gB (eE p k gA gB) = - 16 * z - 96 * Lm - 2426 * a - 738 /\
  e2E p k gA gB = - 16 * z - 102 * Lm - 2426 * a - 736 /\
  Z.of_N (hME p k gA gB) = 48 * z + 312 * Lm + 6864 * a + 2100 /\
  (forall h, st3E p k gA gB h = - 64 * z - 414 * Lm - 9290 * a - 2836 + Z.of_N h) /\
  st2E p k gA gB = 64 * z + 24 * Lm + 8934 * a + 2602 /\
  Z.of_N (G2E p k gA gB) = 64 * z + 408 * Lm + 8934 * a + 2722 /\
  KdmE p = 2 * Lm - 138 * a - 32.
Proof.
  destruct cstE as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0 & W0 & W3 & KT & KD & MR).
  destruct eE_val as [EE EG]. destruct lvE_pa as [Pa A21]. destruct lvE_L as (L0 & L1 & L2 & F4 & HL1).
  destruct (levC m0 l Hm1 HL) as (EUA & EUB & ECA & ECB & _ & EWA & EWB).
  destruct z_bd as [Z0 Z1]. pose proof zB_pred as ZB. pose proof lvE_La as La.
  assert (M1 : mRE p k gA gB = 24 * Lm - 2070 * a - 595 - 15 * z) by (unfold mRE; rewrite MR, EE; lia).
  assert (M2 : eBpF p k gA gB (eE p k gA gB) = - 16 * z - 96 * Lm - 2426 * a - 738).
  { unfold eBpF. rewrite MR, EE, ECB, EWB, L0. lia. }
  assert (M3 : e2E p k gA gB = - 16 * z - 102 * Lm - 2426 * a - 736).
  { unfold e2E, GBE, GBF. rewrite M2, EUB, U1, KT, L0. lia. }
  assert (M4 : Z.of_N (hME p k gA gB) = 48 * z + 312 * Lm + 6864 * a + 2100).
  { unfold hME, hMzF, mmemZ. rewrite M3, W0, C0. lia. }
  assert (M5 : forall h, st3E p k gA gB h = - 64 * z - 414 * Lm - 9290 * a - 2836 + Z.of_N h).
  { intro h. unfold st3E, lin3s2_train.stepZ. rewrite M3, W0, C0. lia. }
  assert (M6 : st2E p k gA gB = 64 * z + 24 * Lm + 8934 * a + 2602).
  { unfold st2E, lin3s2_train.stepZ, lin3d28_climb.cstep. rewrite M4, EE, B1, W3, C3, Lp6_Z, L0. lia. }
  repeat split; try assumption; try lia.
  unfold G2E, G1F. rewrite M6, U3. lia.
Qed.
Local Notation M2 := (S (S (lp l))).
Local Notation G2 := (G2E (lp l) (kOf l) (lgA l) (lgB l)).
Local Notation EV := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (kOf l) (lgA l) (lgB l))).
Theorem frE : Ew (lin3e82_word.wFresh M2) = 192 * Lm - 138 * a + 10 /\ Z.of_N (lin3s7_blk.cellsW (lin3e82_word.wFresh M2)) = Z.of_nat p + 4.
Proof.
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HL)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & _ & _ & _ & EF).
  destruct lvE_L as (_ & _ & _ & F4 & _). pose proof (lev_a4 m0 l Hm1 HL) as A4.
  unfold lin3e82_word.wFresh. split.
  - rewrite EF, <- A4. replace (Z.of_nat (p + 3)) with (Z.of_nat p + 3) by lia. rewrite Z.pow_add_r, F4 by lia. change (4 ^ 3) with 64. lia.
  - exact A8.
Qed.
(* the price and the count of the second contact *)
Theorem priceE : lin3e22_fam.freshPrice M2 G2 = - 64 * z - 24 * Lm - 9072 * a - 2646 /\ cntE M2 p G2 = 64 * z + 416 * Lm + 8888 * a + 2714.
Proof.
  destruct frE as [EF EC]. destruct numE as (_ & _ & _ & _ & _ & _ & EG & _). destruct lvE_pa as [Pa A21].
  destruct lvE_L as (_ & _ & _ & F4 & HL1). destruct z_bd as [Z0 Z1]. pose proof lvE_La as La. split.
  - unfold lin3e22_fam.freshPrice. rewrite EF. replace (Z.of_nat (S M2)) with (Z.of_nat p + 3) by lia. rewrite Z.pow_add_r, F4 by lia. change (4 ^ 3) with 64. lia.
  - unfold cntE, qKz. rewrite EC, EG. replace (Z.of_nat (S (S (p - 1)))) with (Z.of_nat p + 1) by lia. rewrite Z.pow_add_r, F4 by lia. change (4 ^ 1) with 4. lia.
Qed.
Lemma EvE_bd : Lm <= EV /\ EV <= 300 * 16 ^ Z.of_nat p.
Proof.
  destruct lvE_L as (_ & _ & _ & F4 & HL1). destruct z_bd as [Z0 Z1]. destruct lvE_pa as [Pa A21]. pose proof lvE_La as La.
  pose proof (lin3e22_aend.exitV_15 p M2 (lin3e22_fam.freshPrice M2 G2)) as V. fold (EvEF M2 p G2) in V. rewrite (proj1 priceE) in V.
  replace (Z.of_nat (S (M2 + p))) with (Z.of_nat p + Z.of_nat p + 3) in V by lia. rewrite !Z.pow_add_r, pow4_sq in V by lia. change (4 ^ 3) with 64 in V.
  rewrite pow4_sq. set (P4 := 4 ^ Z.of_nat p) in *. set (Y := - 64 * z - 24 * Lm - 9072 * a - 2646) in *.
  assert (B : 120 * P4 <= Y <= 126 * P4) by (unfold Y; lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ P4 ltac:(lia) (proj2 B)) as U. pose proof (Z.mul_le_mono_nonneg_l _ _ P4 ltac:(lia) (proj1 B)) as U0.
  assert (HQ : 256 * P4 <= P4 * P4) by (apply Z.mul_le_mono_nonneg_r; lia).
  replace (P4 * (120 * P4)) with (120 * (P4 * P4)) in U0 by ring. replace (480 * P4 * Y) with (480 * (P4 * Y)) in V by ring. replace (P4 * (126 * P4)) with (126 * (P4 * P4)) in U by ring.
  set (U1 := P4 * Y) in *. set (QQ := P4 * P4) in *. clearbody U1 QQ Y. lia.
Qed.
Theorem aE_val : stopA true l = EV + 64 * z + 416 * Lm + 9072 * a + 2784.
Proof. destruct lvE_pa as [Pa A21]. unfold stopA, stopM, stopQ, stopG, aF. rewrite (proj2 priceE). lia. Qed.
End Real.
End lin3e72_num.

Module lin3e72_climb.
Import lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e69_lci lin3m3_reent lin3e70_chk lin3e72_lev lin3e72_num.
Local Open Scope Z_scope.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation E := (16 ^ Z.of_nat (kOf l)).
Local Notation M2 := (S (S (lp l))).
Local Notation G2 := (G2E (lp l) (kOf l) (lgA l) (lgB l)).
Lemma reent_at h :
  let s := lin3s2_train.stepZ (lin3d25_comp.Uout (S (S p))) (lin3d25_comp.cA (S (S p))) (lin3s2_train.pw2 (S (S p))) (lin3d28_climb.cstep (S p) (eE p k gA gB) (6 * lin3k_phi.Lp p)%nat) h in
  0 <= s + lin3d25_comp.Uout (S (S p)) -> Reent (S p) (GsF p k gA gB) (6 * lin3b1_jump.LpN p) h (eE p k gA gB) s.
Proof.
  intros s Hs.
  destruct (cstE m0 l Hm He HL) as (_ & _ & _ & _ & B1 & _ & _ & T3 & _).
  destruct (eE_val m0 l Hm He HL) as [EE _]. destruct (lvE_pa m0 l Hm He HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HL) as (L0 & L1 & L2 & F4 & HL1). destruct (z_bd m0 l Hm He HL) as [Z0 Z1].
  pose proof (lvE_La m0 l Hm He HL) as La.
  assert (Ew : Z.even (eE p k gA gB) = true).
  { rewrite EE. destruct (z15 m0 l Hm He HL) as (Z15 & _). apply Z.even_spec. exists (8 * z + 696 * E + 45 * Lm + 1155 * a + 354). lia. }
  assert (E1 : lin3d28_climb.cstep (S p) (eE p k gA gB) (6 * lin3k_phi.Lp p)%nat = 2 * (2 * z + 12 * Lm + 207 * a + 62)).
  { unfold lin3d28_climb.cstep. rewrite EE, B1, Lp6_Z, L0. lia. }
  unfold Reent. cbv zeta. rewrite lin3e55_even.LpN_nat6, E1, T3, Z.even_mul. split; [reflexivity|]. split; [exact Ew|]. split; [rewrite N2Z.inj_mul, LpN_LN, L0; lia|].
  split; [lia|]. split; [reflexivity|]. split; [unfold s; rewrite E1; reflexivity|exact Hs].
Qed.
Theorem reentE : Reent (S p) (GsF p k gA gB) (6 * lin3b1_jump.LpN p) (hME p k gA gB) (eE p k gA gB) (st2E p k gA gB).
Proof.
  apply reent_at. fold (st2E p k gA gB).
  destruct (cstE m0 l Hm He HL) as (_ & _ & _ & U3 & _). destruct (numE m0 l Hm He HL) as (_ & _ & _ & _ & _ & M6 & _).
  destruct (z_bd m0 l Hm He HL) as [Z0 Z1]. destruct (lvE_pa m0 l Hm He HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HL) as (L0 & L1 & L2 & F4 & HL1). pose proof (lvE_La m0 l Hm He HL) as La.
  rewrite M6, U3. lia.
Qed.
Theorem even_crosses : lin3e22_fam.crosses p M2 G2.
Proof.
  destruct (priceE m0 l Hm He HL) as [P _]. destruct (numE m0 l Hm He HL) as (_ & _ & _ & _ & _ & _ & EG & _).
  destruct (lvE_pa m0 l Hm He HL) as [Pa A21]. destruct (lvE_L m0 l Hm He HL) as (_ & _ & _ & F4 & HL1).
  destruct (z_bd m0 l Hm He HL) as [Z0 Z1]. pose proof (lvE_La m0 l Hm He HL) as La.
  split; [lia|]. split; [lia|]. split; [lia|]. rewrite P, F4. split; [|lia].
  replace (- 64 * z - 24 * Lm - 9072 * a - 2646) with (0 + 2 * (- 32 * z - 12 * Lm - 4536 * a - 1323)) by ring. rewrite Z.even_add_mul_2. reflexivity.
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e72_climb.
