From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e16_child lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_first lin3e29_chain lin3e29_m3 lin3e29_p4 lin3e56_memo lin3e63_step lin3e65_const lin3e65_child lin3e65_tp lin3e65_lock lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq lin3e69_stop.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pow16_15 n : exists q, 0 <= q /\ 16 ^ Z.of_nat n = 15 * q + 1.
Proof.
  induction n as [|n [q [Hq IH]]]; [exists 0; split; [lia|reflexivity]|].
  exists (16 * q + 1). rewrite Nat2Z.inj_succ, Z.pow_succ_r, IH by lia. lia.
Qed.
Lemma FF_16 n : FF (2 * n) = 16 ^ Z.of_nat (n + 1).
Proof. unfold FF. replace (Z.of_nat (2 * n + 2)) with (2 * Z.of_nat (n + 1)) by lia. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Theorem N15_div p c K gA gB k' : exists w, N15f p c K gA gB k' = 15 * w.
Proof.
  unfold N15f, UcR. replace (2 * p + 4)%nat with (2 * (p + 2))%nat by lia. rewrite FF_16.
  destruct (pow16_15 (p + 2 + 1)) as [q [_ E]]. rewrite E.
  set (Y := YgL p c K gA gB k' - 8 * Z.of_nat p - 30). set (A := Z.of_N (cwF K) + Z.of_N (GsL p c gA gB k') + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + 12 * Z.of_nat p + 51).
  set (B := Z.of_N (Fb2L p c K gA gB k') - 4). set (P := Z.of_nat (2 * (p + 2))).
  exists (22 * (15 * q * q + 2 * q) - 8 * (P + 3) * (15 * q + 1 + 1) - 2 * (15 * q + 1) * Y + A + B + 10 * q + 8 * Z.of_nat p + 28).
  clearbody Y A B P. ring.
Qed.
Lemma LN_all p c K gA gB k' : (15 * (N15f p c K gA gB k' / 15 + 6 - 6) =? N15f p c K gA gB k') = true.
Proof. destruct (N15_div p c K gA gB k') as [w E]. apply Z.eqb_eq. rewrite E. replace (15 * w) with (w * 15) by ring. rewrite Z.div_mul by lia. ring. Qed.
Lemma ucr_lb x F : 0 <= x -> 1000 * x <= F -> 1000 <= F -> 120 * x * (F + 1) + 127 <= 7 * (F * F).
Proof.
  intros H0 H1 H2. assert (1000 * (x * F) <= F * F) by nia. assert (1000 * F <= F * F) by nia.
  replace (120 * x * (F + 1)) with (120 * (x * F) + 120 * x) by ring. lia.
Qed.
Lemma sq_lb F Q : F = 4096 * Q -> 1 <= Q -> 16000 * Q <= F * F.
Proof. intros -> H. nia. Qed.
Lemma pow4_sq n : 16 ^ Z.of_nat n = 4 ^ Z.of_nat n * 4 ^ Z.of_nat n.
Proof. change 16 with (4 * 4). apply Z.pow_mul_l. Qed.
Lemma mul_le_bd x y b : 0 <= x -> 0 <= y -> y <= b -> 0 <= x * y /\ x * y <= x * b.
Proof. intros. split; nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation G := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Local Notation T := (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l)))).
Local Notation Sv := (EvES (lp l) (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))) + 2)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Lemma zk_rel : zA p c gA gB k = 16 * zA p c gA gB kk + 678 + 2310 * a /\ zB p c gA gB kk = - 228 - 770 * a - 6 * L - 4 * zA p c gA gB kk.
Proof.
  destruct (z_closed m0 l Hm HN HL kk) as [A1 B1]. destruct (z_closed m0 l Hm HN HL (S kk)) as [A2 _].
  rewrite (Skk m0 l Hm HN HL) in A2. split; [|exact B1].
  rewrite <- (Skk m0 l Hm HN HL) in A2 at 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r in A2 by lia.
  set (X := - (3312 + 5760 * a) * 16 ^ Z.of_nat kk) in *.
  replace (- (3312 + 5760 * a) * (16 * 16 ^ Z.of_nat kk)) with (16 * X) in A2 by (unfold X; ring).
  clearbody X. lia.
Qed.
Lemma T_bd : 0 <= T /\ T + 2 <= 8 * (3 * L + 1).
Proof.
  rewrite (T_val m0 l Hm HN HL). destruct (G_val m0 l Hm HN HL) as [G0 _].
  destruct (z_closed m0 l Hm HN HL k) as [A1 _]. pose proof (lev_am m0 l Hm HN HL) as Am.
  assert (E1 : 1 <= 16 ^ Z.of_nat k) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  assert (AE1 : a <= ae) by (unfold ae; apply mul_ge1; lia).
  set (za := zA p c gA gB k) in *. clearbody E ae za. lia.
Qed.
Lemma Q_bd : 3 * L + 1 <= Q /\ 2208 * a + 577 <= Q /\ 4 ^ Z.of_nat p * 4 = 3 * L + 1.
Proof.
  pose proof (lev_L4 m0 l Hm HN HL) as L4. pose proof (lev_Lp m0 l Hm HN HL) as Lp16. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  pose proof (lev_am m0 l Hm HN HL) as Am.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in L4 by lia. rewrite pow4_sq.
  set (P4 := 4 ^ Z.of_nat p) in *. clearbody P4.
  assert (P4 * 4 <= P4 * P4) by nia. lia.
Qed.
Lemma Sv_bd : 273 * Q - 6 <= Sv /\ Sv <= 4370 * Q.
Proof.
  destruct T_bd as [T0 T1]. destruct Q_bd as (_ & _ & E4). unfold EvES.
  rewrite pow4_sq in *. set (P4 := 4 ^ Z.of_nat p) in *.
  destruct (mul_le_bd P4 (T + 2) (8 * (3 * L + 1)) ltac:(unfold P4; apply Z.pow_nonneg; lia) ltac:(lia) T1) as [U0 U1].
  replace (1920 * P4 * (T + 2)) with (1920 * (P4 * (T + 2))) by ring.
  replace (P4 * (8 * (3 * L + 1))) with (32 * (P4 * P4)) in U1 by (rewrite <- E4; ring).
  set (U := P4 * (T + 2)) in *. set (QQ := P4 * P4) in *. clearbody U QQ. lia.
Qed.
Lemma eEnd_val h : eEnd p c gA gB kk h = h + T - 30 * L - 218 * a - 72.
Proof.
  destruct (levC m0 l Hm HN HL) as (_ & _ & _ & ECB & _ & _ & _ & _ & EWB). destruct zk_rel as [R1 R2].
  pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold eEnd. rewrite (T_val m0 l Hm HN HL), EWB, ECB, R2, R1. lia.
Qed.
Lemma aSZ_val : aSZ p K G = Sv + 32 * L - T + 16.
Proof.
  destruct (G_val m0 l Hm HN HL) as [_ EG]. destruct (EvF_lv m0 l Hm HN HL) as [_ Ecw]. destruct HN as (Hp & _).
  pose proof (qKv_k p Hp) as Eq. pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (T_val m0 l Hm HN HL) as ET.
  unfold aSZ. rewrite Ecw, EG, N2Z.inj_add, N2Z.inj_mul. fold L. change (Z.of_N 6) with 6.
  set (q := Z.of_N (qKv K)) in *. set (za := zA p c gA gB k) in *. set (tt := T) in *. set (ss := Sv). clearbody q za tt ss. lia.
Qed.
Lemma Fb2_val : Z.of_N (Fb2L p c K gA gB kk) = Sv - 80 * a - 22 /\ 4100 <= Sv - 80 * a - 22.
Proof.
  destruct (levC m0 l Hm HN HL) as (_ & _ & _ & _ & _ & _ & EKd & _). destruct Sv_bd as [S0 _]. destruct Q_bd as (_ & Q1 & _).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  unfold Fb2L, FbE. rewrite eEnd_val, aSZ_val, EKd.
  set (ss := Sv) in *. set (qq := Q) in *. set (tt := T). clearbody ss qq tt. lia.
Qed.
Theorem Yg_val : YgL p c K gA gB kk = 80 * a + 28.
Proof. destruct Fb2_val as [E _]. unfold YgL, lin3e29_p4.YgZ. fold (Fb2L p c K gA gB kk). rewrite E. change (Z.of_nat 2) with 2. lia. Qed.
End Real.
#[local] Unset Default Proof Using.
