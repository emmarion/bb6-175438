From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e106_link.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e65_const lin3e65_lock lin3e69_seq lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e72_ind lin3e74_cyc lin3e69_stop lin3e76_gap lin3e76_odd lin3e36_res lin3e29_chain lin3e71_step lin3e95_odd lin3e95_even lin3e17_any lin3e98_real lin3e72_join lin3e76_stop lin3e76_num lin3e96_ind lin3e93_sweep lin3e140_dth.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma odd_vnum (P F a aF PF PaF PP Y GKz p : Z) :
  P = 768 * aF + 256 * F -> PP = 768 * PaF + 256 * PF -> 1 <= F -> 5 <= a -> 0 <= aF -> 0 <= PF -> 0 <= PaF -> 4096 * PF <= PP ->
  1000000 <= P -> 1000000 * P <= PP -> a <= P -> p = 46 * a + 12 -> P <= PF ->
  15 * Y = 47040 * PP - 167040 * (16 * PF) + 390 * P - 1044 * (16 * F) + 1920 * a + 624 ->
  5 * GKz = 160 * (1440 * PaF + 828 * PF) + (1440 * aF + 828 * F) - 160 * P - 2020 * a - 668 ->
  24 * p + 60 <= 2 * (4096 * PP) - 8 - 2 * Y.
Proof. intros. lia. Qed.
Theorem val_odd m0 l Fb0 : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l ->
  12 * Z.of_nat (2 * lp l + 5) <= Ew (ZfO m0 l Fb0).
Proof.
  intros Hm Ho HR. set (p := lp l). pose proof HR as (_ & HN & HL & _).
  destruct (spec_odd m0 l Hm Ho HR Fb0) as (_ & Hok & H1 & HLn & _ & HEv & _). fold p in HEv, HLn.
  destruct (atomsO m0 l Hm Ho HN HL) as (A1 & A2 & A3 & A4 & A5 & A6).
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2. pose proof (lev_pa m0 l Hm HN HL) as Pa. fold p in Pa.
  pose proof (P4_big m0 l Hm HN HL) as PB.
  pose proof (Yodd_val m0 l Hm Ho HR Fb0) as Y15. fold p in Y15.
  pose proof (GK_val m0 l Hm HN HL (lin3e63_step.kOf l - 1)) as GV.
  assert (EK : 16 ^ Z.of_nat (lin3e63_step.kOf l) = 16 * 16 ^ Z.of_nat (lin3e63_step.kOf l - 1)).
  { replace (Z.of_nat (lin3e63_step.kOf l)) with (Z.of_nat (lin3e63_step.kOf l - 1) + 1) by lia. rewrite Z.pow_add_r by lia. change (16 ^ 1) with 16. ring. }
  rewrite EK in *. fold p in A1, A3, A5, PB, Y15, GV.
  set (Y := YsZ p (KfL p) _ _) in *. set (GKz := Z.of_N (GK (m0 + 2) (lin3e63_step.kOf l - 1))) in *.
  set (F := 16 ^ Z.of_nat (lin3e63_step.kOf l - 1)) in *. set (P := 4 ^ Z.of_nat p) in *. set (a := aL m0) in *.
  assert (F1 : 1 <= F) by (unfold F; apply (Z.pow_le_mono_r 16 0); lia).
  assert (PF0 : 0 <= P * F) by (apply Z.mul_nonneg_nonneg; lia).
  assert (aF0 : 0 <= a * F) by (apply Z.mul_nonneg_nonneg; lia).
  assert (PaF0 : 0 <= P * (a * F)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HP : P = 768 * (a * F) + 256 * F) by lia.
  assert (HPP : P * P = 768 * (P * (a * F)) + 256 * (P * F)).
  { transitivity (P * (768 * (a * F) + 256 * F)); [f_equal; exact HP | ring]. }
  assert (HPF : 4096 * (P * F) <= P * P).
  { replace (4096 * (P * F)) with (P * (4096 * F)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (HPb : 1000000 * P <= P * P) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (HPF1 : P <= P * F) by (rewrite <- (Z.mul_1_r P) at 1; apply Z.mul_le_mono_nonneg_l; lia).
  pose proof (odd_vnum P F a (a * F) (P * F) (P * (a * F)) (P * P) Y GKz (Z.of_nat p) HP HPP F1 A4 aF0 PF0 PaF0 HPF PB HPb A5 Pa HPF1
              ltac:(lia) ltac:(lia)) as N1.
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). fold P in QQ.
  assert (EvZ : Ew (ZfO m0 l Fb0) = 2 * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y) by (rewrite <- Ew_Ev, HEv; lia).
  rewrite Q6, QQ in EvZ. rewrite EvZ. lia.
Qed.
Lemma even_vnum (u Fk a aF uF ua uaF uu Y p : Z) :
  u = 768 * aF + 256 * Fk -> uu = 768 * uaF + 256 * uF -> 16384 * uF <= uu -> 50000000 * ua <= uu -> 1000000000 * u <= uu ->
  0 <= uF -> 0 <= ua -> 1000000000 <= u -> 16384 * Fk <= u -> 50000000 * a <= u -> 65536 <= Fk -> 21 <= a -> 0 <= aF -> p = 46 * a + 12 ->
  15 * Y = 61440 * uu - 171048960 * uF - 1382400 * ua - 448800 * u - 1069056 * Fk - 6720 * a - 2184 ->
  24 * p + 60 <= 4096 * (16 * uu) - 8 - 2 * Y.
Proof. intros. lia. Qed.
Theorem val_even m0 l Fb : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb ->
  12 * Z.of_nat (2 * lp l + 5) <= Ew (ZfE l Fb).
Proof.
  intros Hm He HR HF. set (p := lp l). pose proof HR as (_ & HN & HL & _).
  assert (Hm1 : (1 <= m0)%nat) by lia.
  destruct (spec_even m0 l Hm He HR Fb HF) as (_ & Hok & H1 & HLn & _ & HEv & _). fold p in HEv, HLn.
  destruct (atoms m0 l Hm He HN HL) as (A1 & _ & _ & A4 & A5 & _ & A7 & A8 & A9 & _).
  destruct (bnds m0 l Hm He HN HL) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  pose proof (Yeven_val m0 l Hm He HR Fb HF) as Y15. fold p in Y15.
  fold p in A1, A5, A9, B1, B2, B3, B4, B5, B6, B7, B8, B9.
  set (Y := YF (S (S p)) p _ _) in *.
  set (Fk := 16 ^ Z.of_nat (lin3e63_step.kOf l - 1)) in *. set (u := 4 ^ Z.of_nat (p - 1)) in *. set (a := aL m0) in *.
  assert (aF0 : 0 <= a * Fk) by (apply Z.mul_nonneg_nonneg; lia).
  pose proof (even_vnum u Fk a (a * Fk) (u * Fk) (u * a) (u * (a * Fk)) (u * u) Y (Z.of_nat p) A5 ltac:(lia) B1 B2 B3 B4 B5 B6 B8 B9 A7 A8 aF0 A9
              ltac:(lia)) as N1.
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). rewrite A1 in QQ.
  assert (EvZ : Ew (ZfE l Fb) = 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y) by (rewrite <- Ew_Ev, HEv; lia).
  rewrite Q6, QQ in EvZ. rewrite EvZ. lia.
Qed.
Theorem valL m Fb1 : 12 * Z.of_nat (qS m) <= Ew (ZL m Fb1).
Proof.
  unfold qS, ZL. destruct (Nat.even m) eqn:Em.
  - exact (val_odd (S m) (seqL m) Fb1 ltac:(lia) ltac:(rewrite Nat.odd_succ; exact Em) (memo_seq_closed m)).
  - assert (Ho : Nat.odd m = true) by (unfold Nat.odd; rewrite Em; reflexivity).
    exact (val_even (S m) (seqL m) (FbStop m Fb1) (proj1 (n_ev m Ho)) (proj2 (n_ev m Ho)) (memo_seq_closed m) (FbStop_real m Fb1 Em)).
Qed.
Theorem needL_ub m Fb1 : needL m Fb1 <= 2 * 4 ^ Z.of_nat (S (qS m)) + 8 * Z.of_nat (Lp (qS m - 1)) + 4.
Proof.
  unfold needL. destruct (specL_form m Fb1) as (_ & _ & _ & HL).
  pose proof (Ew_ub (ZL m Fb1)) as HU. rewrite HL in HU. rewrite lin3e93_sweep.p4_eq.
  assert (HP4 : 0 < 4 ^ Z.of_nat (S (qS m))) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh : (hL m <= 1)%nat) by (unfold hL; destruct (Nat.even m); lia).
  assert ((1 - Z.of_nat (hL m)) * 4 ^ Z.of_nat (S (qS m)) <= 4 ^ Z.of_nat (S (qS m))) by nia.
  lia.
Qed.
