From L3 Require lin3e0_fastphi lin3m2_rcfg.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq lin3m3_reent lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e69_stop lin3e55_chk lin3e70_chk lin3d32_climb lin3e72_lev lin3e72_num lin3e72_word.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma p16_4 n : 16 ^ Z.of_nat n = 4 ^ Z.of_nat (2 * n).
Proof. replace (Z.of_nat (2 * n)) with (2 * Z.of_nat n) by lia. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma toN_lt T n : 0 <= T -> T < 4 ^ Z.of_nat n -> (Z.to_N T <? 4 ^ N.of_nat n)%N = true.
Proof. intros H0 H1. apply N.ltb_lt. apply N2Z.inj_lt. rewrite p4_NZ, Z2N.id by lia. exact H1. Qed.
Lemma toN_mod4 T q : 0 <= T -> T = 4 * q -> (Z.to_N T mod 4 =? 0)%N = true.
Proof.
  intros H0 E. apply N.eqb_eq. apply N2Z.inj. rewrite N2Z.inj_mod, Z2N.id by lia. rewrite E, Z.mul_comm. apply Z_mod_mult.
Qed.
Lemma and10 (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : bool) :
  b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true -> b7 = true -> b8 = true -> b9 = true -> b10 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 = true.
Proof. intros. subst. reflexivity. Qed.
Lemma and14 (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : bool) :
  b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true -> b7 = true -> b8 = true -> b9 = true -> b10 = true ->
  b11 = true -> b12 = true -> b13 = true -> b14 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11 && b12 && b13 && b14 = true.
Proof. intros. subst. reflexivity. Qed.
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
Local Notation M2 := (S (S (lp l))).
Local Notation G2 := (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Lemma ev_rt : exists r t, m0 = (2 * r)%nat /\ (1 <= r)%nat /\ k = (t + r + 1)%nat /\ (3 <= t)%nat /\ (2 * k + m0 + 4 = p)%nat /\
  3 * a + 1 = 4 * 16 ^ Z.of_nat r.
Proof.
  pose proof He as He'. apply Nat.even_spec in He'. destruct He' as [r Er]. destruct (kOf_par m0 l ltac:(lia) HN HL) as [_ Kp].
  specialize (Kp He).
  pose proof (lev_am m0 l ltac:(lia) HN HL) as Am. destruct (lvE_pa m0 l Hm He HN HL) as [Pa _].
  exists r, (k - r - 1)%nat. repeat split; try lia.
  pose proof (lev_a4 m0 l ltac:(lia) HN HL) as A4. rewrite A4, Er.
  replace (Z.of_nat (S (2 * r))) with (Z.succ (2 * Z.of_nat r)) by lia. rewrite Z.pow_succ_r, Z.pow_mul_r by lia. reflexivity.
Qed.
Theorem climbE : exists x, climbChk (S p) (eE p c k gA gB + lin3m2_rcfg.c1F (S p)) [Z.of_N (6 * lin3e0_fastphi.LpF p)] (0%nat, []) = Some x.
Proof.
  destruct ev_rt as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (cstE m0 l Hm He HN HL) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C1 & _).
  destruct (eE_val m0 l Hm He HN HL) as [EE _]. destruct (z15 m0 l Hm He HN HL) as (Z15 & _).
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa _]. destruct (lvE_L m0 l Hm He HN HL) as (L0 & _ & _ & F4 & HL1).
  destruct (gdb_ok _ (cw_gdb m0 t r)) as (N1 & O1 & _). destruct (gdb_ok _ (gdb_snocD _ (cw_gdb m0 t r))) as (_ & O2 & _).
  eexists. apply (climb_one (S p) (cw m0 t r)); try assumption.
  - rewrite cw_len. lia.
  - pose proof (cw_Tv m0 t r) as HT. replace (m0 + 2 * t + 2 * r + 6)%nat with p in HT by lia.
    apply (f_equal Z.of_N) in HT. rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_NZ, !p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EE2 : E = 16 * (16 ^ Z.of_nat t * 16 ^ Z.of_nat r)).
    { rewrite Ek. replace (Z.of_nat (t + r + 1)) with (Z.succ (Z.of_nat t + Z.of_nat r)) by lia.
      rewrite Z.pow_succ_r, Z.pow_add_r by lia. reflexivity. }
    rewrite EE, C1. rewrite F4 in HT. rewrite EE2 in Z15.
    set (YX := 16 ^ Z.of_nat t * 16 ^ Z.of_nat r) in *. set (X := 16 ^ Z.of_nat r) in *. set (TT := Z.of_N (Tv (cw m0 t r))) in *.
    set (zz := z) in *. clearbody YX X TT zz. lia.
  - rewrite N2Z.inj_mul, LpF_Z, L0. cbn [Z.of_N]. lia.
Qed.
Theorem reentE : isS (reentChk (S p) (GsF p c k gA gB) (6 * lin3e0_fastphi.LpF p) (hME p c k gA gB)) = true.
Proof.
  destruct climbE as [x Hx].
  destruct (cstE m0 l Hm He HN HL) as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0 & W0 & W3 & KT & KD & C1 & MR).
  destruct (eE_val m0 l Hm He HN HL) as [EE EG]. destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1). destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1].
  pose proof (lvE_La m0 l Hm He HN HL) as La. destruct (numE m0 l Hm He HN HL) as (_ & _ & _ & M4 & _ & M6 & _).
  pose proof (z_even m0 l Hm He HN HL) as ZE.
  assert (E1 : cstepN (S p) (eE p c k gA gB) (6 * lin3e0_fastphi.LpF p) = 4 * z + 24 * Lm + 414 * a + 124).
  { unfold cstepN. rewrite EE, B1, N2Z.inj_mul, LpF_Z, L0. cbn [Z.of_N]. lia. }
  unfold reentChk. cbv zeta. fold (eE p c k gA gB). rewrite Hx. fold (st2E p c k gA gB).
  rewrite E1, M6, T3, U3.
  replace (4 * z + 24 * Lm + 414 * a + 124 <=? - (3 * Z.of_nat p + 8)) with true by (symmetry; apply Z.leb_le; lia).
  replace (Z.even (4 * z + 24 * Lm + 414 * a + 124)) with true.
  2: { symmetry. replace (4 * z + 24 * Lm + 414 * a + 124) with (2 * (2 * z + 12 * Lm + 207 * a + 62)) by ring. rewrite Z.even_mul. reflexivity. }
  replace (0 <=? 64 * z + 24 * Lm + 8934 * a + 2602 + (384 * Lm + 120)) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.
Lemma win_size : (4 * N.of_nat (2 * p + 4) + 7 <= 4 ^ N.of_nat (m0 + 5))%N /\ (3 * m0 + 20 <= p)%nat.
Proof.
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. pose proof (lev_am m0 l ltac:(lia) HN HL) as Am.
  pose proof (lev_a4 m0 l ltac:(lia) HN HL) as A4. split; [|lia].
  apply N2Z.inj_le. rewrite p4_NZ. replace (Z.of_nat (m0 + 5)) with (Z.of_nat (S m0) + 4) by lia.
  rewrite Z.pow_add_r, <- A4 by lia. change (4 ^ 4) with 256. lia.
Qed.
Theorem landE : land0B M2 p (m0 + 5) G2 = true.
Proof.
  destruct ev_rt as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (frE m0 l Hm He HN HL) as [EF EC]. destruct (numE m0 l Hm He HN HL) as (_ & _ & _ & _ & _ & _ & EG & _).
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1).
  destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1]. pose proof (lvE_La m0 l Hm He HN HL) as La.
  destruct (z15 m0 l Hm He HN HL) as (Z15 & _). destruct win_size as [WS WP].
  assert (ED : Ev (frW M2) - Z.of_N G2 = - 64 * z - 216 * Lm - 9072 * a - 2712) by lia.
  destruct (txV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  assert (HC : (Z.to_N (Ev (frW M2) - Z.of_N G2) mod 4 ^ N.of_nat (S (2 * r + 6)))%N = Tv (txW r)).
  { apply cong_mod; [lia | apply txW_len |].
    pose proof (txW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : 4 ^ Z.of_nat (S (2 * r + 6)) = 16384 * 16 ^ Z.of_nat r).
    { replace (Z.of_nat (S (2 * r + 6))) with (2 * Z.of_nat r + 7) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (4 ^ 2) with 16. change (4 ^ 7) with 16384. ring. }
    replace (15 * (Ev (frW M2) - Z.of_N G2 - Z.of_N (Tv (txW r)))) with (89088 * E + 840 * 4 ^ Z.of_nat p + (-12) * 4 ^ Z.of_nat (S (2 * r + 6))).
    2: { rewrite EP, F4, ED. set (X := 16 ^ Z.of_nat r) in *. set (TV := Z.of_N (Tv (txW r))) in *. set (EE := E) in *. set (zz := z) in *.
         clearbody X TV EE zz. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|]; apply Z.divide_mul_r.
    - rewrite p16_4. apply p4_dvd. lia.
    - apply p4_dvd. lia.
    - apply Z.divide_refl. }
  rewrite EW in HC.
  destruct (win_mod _ _ _ _ _ HC ltac:(lia) NV ltac:(discriminate)) as [WL WD]. rewrite LV in WL, WD.
  replace (m0 + 5)%nat with (S (2 * r + 4)) by lia.
  unfold land0B. cbv zeta. apply and10.
  - apply Z.leb_le. lia.
  - apply (toN_mod4 _ (- 16 * z - 54 * Lm - 2268 * a - 678)); lia.
  - apply toN_lt; [lia|]. replace (Z.of_nat (S M2)) with (Z.of_nat p + 3) by lia. rewrite Z.pow_add_r, F4 by lia. change (4 ^ 3) with 64. lia.
  - reflexivity.
  - apply Nat.leb_le. lia.
  - exact WD.
  - rewrite WL. exact OB.
  - apply N.leb_le. replace (S (2 * r + 4)) with (m0 + 5)%nat by lia. lia.
  - reflexivity.
  - apply N.leb_le. lia.
Qed.
Lemma offE0 T G g : T = - 256 * z - 870 * Lm - 36288 * a - 10842 -> Z.of_N G = 6 * Lm - 4 -> (4100 <= g)%N ->
  offB (p - 1) (S M2) (m0 + 5) (m0 + 6) T G g = true.
Proof.
  intros ET EG Hg. destruct ev_rt as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1).
  destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1]. pose proof (lvE_La m0 l Hm He HN HL) as La.
  destruct (z15 m0 l Hm He HN HL) as (Z15 & _). destruct win_size as [WS WP].
  destruct (ttV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  assert (HT0 : 0 <= T) by lia.
  assert (HC : (Z.to_N T mod 4 ^ N.of_nat (S (2 * r + 7)))%N = Tv (ttW r)).
  { apply cong_mod; [lia | apply ttW_len |].
    pose proof (ttW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : 4 ^ Z.of_nat (S (2 * r + 7)) = 65536 * 16 ^ Z.of_nat r).
    { replace (Z.of_nat (S (2 * r + 7))) with (2 * Z.of_nat r + 8) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (4 ^ 2) with 16. change (4 ^ 8) with 65536. ring. }
    replace (15 * (T - Z.of_N (Tv (ttW r)))) with (356352 * E + 3330 * 4 ^ Z.of_nat p + (-12) * 4 ^ Z.of_nat (S (2 * r + 7))).
    2: { rewrite EP, F4, ET. set (X := 16 ^ Z.of_nat r) in *. set (TV := Z.of_N (Tv (ttW r))) in *. set (EE := E) in *. set (zz := z) in *.
         clearbody X TV EE zz. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|]; apply Z.divide_mul_r.
    - rewrite p16_4. apply p4_dvd. lia.
    - apply p4_dvd. lia.
    - apply Z.divide_refl. }
  assert (H2 : (2 * 4 ^ N.of_nat p <= Z.to_N T)%N).
  { apply N2Z.inj_le. rewrite N2Z.inj_mul, p4_NZ, Z2N.id, F4 by lia. cbn [Z.of_N]. lia. }
  assert (Hn1 : (S (2 * r + 7) <= p)%nat) by (clear - Em Kp Ek Ht; lia).
  assert (Hn2 : (S (length (ttV r)) <= 2 * r + 7)%nat) by (rewrite LV; clear; lia).
  assert (E6 : (m0 + 6)%nat = S (2 * r + 5)) by (clear - Em; lia).
  assert (B3 : Nat.leb 2 (m0 + 5) = true) by (apply Nat.leb_le; clear; lia).
  assert (B4 : Nat.leb (m0 + 5) (S (2 * r + 5)) = true) by (apply Nat.leb_le; clear - Em; lia).
  assert (B5 : Nat.leb (2 * (m0 + 5) + S (2 * r + 5)) (p - 1) = true) by (apply Nat.leb_le; clear - Em WP; lia).
  assert (B6 : Nat.leb (S (2 * r + 5)) (S M2) = true) by (apply Nat.leb_le; clear - Em WP; lia).
  assert (B7 : (4 * N.of_nat (S M2 + (p - 1)) + 7 <=? 4 ^ N.of_nat (m0 + 5))%N = true).
  { apply N.leb_le. replace (S M2 + (p - 1))%nat with (2 * p + 2)%nat by (clear - WP; lia). clear - WS. lia. }
  assert (B11 : (4 ^ N.of_nat (S M2) + 4 ^ N.of_nat (p - 1) <=? Z.to_N T)%N = true).
  { apply N.leb_le. apply N2Z.inj_le. rewrite N2Z.inj_add, !p4_NZ, Z2N.id by exact HT0.
    replace (Z.of_nat (S M2)) with (Z.of_nat p + 3) by (clear; lia). rewrite Z.pow_add_r, F4 by (clear; lia). change (4 ^ 3) with 64.
    assert (4 ^ Z.of_nat (p - 1) <= 4 ^ Z.of_nat p) by (apply Z.pow_le_mono_r; clear - WP; lia). clear HC H2. lia. }
  assert (B12 : (Z.to_N T <? 4 ^ N.of_nat (S (S M2)))%N = true).
  { apply toN_lt; [exact HT0|]. replace (Z.of_nat (S (S M2))) with (Z.of_nat p + 4) by (clear; lia). rewrite Z.pow_add_r, F4 by (clear; lia).
    change (4 ^ 4) with 256. clear HC H2. lia. }
  assert (B13 : (6 <=? G)%N = true) by (apply N.leb_le; clear - EG HL1 La Pa A21; lia).
  assert (Ep1 : S (p - 1) = p) by (clear - WP; lia).
  destruct (off_win _ p _ _ H2 HC Hn1) as [Hx Hx4].
  rewrite EW in Hx.
  destruct (win_mod _ _ _ _ _ Hx Hn2 NV ltac:(discriminate)) as [WL WD]. rewrite LV in WL, WD.
  rewrite E6. unfold offB. cbv zeta. rewrite Ep1. apply and14.
  - apply Z.leb_le. exact HT0.
  - apply N.leb_le. exact H2.
  - exact B3.
  - exact B4.
  - exact B5.
  - exact B6.
  - exact B7.
  - apply N.eqb_eq. exact Hx4.
  - exact WD.
  - rewrite WL. exact OB.
  - exact B11.
  - exact B12.
  - exact B13.
  - apply N.leb_le. exact Hg.
Qed.
Theorem offAllE g : (4100 <= g)%N -> offAllB M2 p (m0 + 5) (m0 + 5) (m0 + 6) G2 g = true.
Proof.
  intro Hg. destruct (tailE m0 l Hm He HN HL) as (EM & _ & Eq & EMt & ETt & EGt & _).
  pose proof (lvE_p3 m0 l Hm He HN HL) as Hp.
  unfold offAllB. cbv zeta. rewrite EM, landE, Eq, EMt, (offE0 _ _ g ETt EGt Hg).
  replace (Nat.leb 2 p) with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
Qed.
End Real.
#[local] Unset Default Proof Using.
