From L3 Require lin3e16_chk lin3e69_step.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_child lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3m3_beven lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e69_stop lin3e69_size lin3e65_child lin3e68_even lin3e70_child lin3e70_chk lin3e70_step lin3e70_real lin3e71_cert lin3e71_step lin3e72_lev lin3e72_num lin3e72_climb.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition WE (m0 : nat) : EWit := mkEW (m0 + 5) (m0 + 5) (m0 + 6) (qW m0) (qW m0) (sW m0) (a1W m0) (qW m0) 1 (jW m0) (jW m0).
Lemma sq_lb2 F Q : F = 4096 * Q -> 1 <= Q -> 16000000 * Q <= F * F.
Proof. intros -> H. nia. Qed.
Lemma and5 (b1 b2 b3 b4 b5 : bool) : b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b1 && b2 && b3 && b4 && b5 = true.
Proof. intros. subst. reflexivity. Qed.
Lemma and6 (b1 b2 b3 b4 b5 b6 : bool) : b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 = true.
Proof. intros. subst. reflexivity. Qed.
Lemma and4 (b1 b2 b3 b4 : bool) : b1 = true -> b2 = true -> b3 = true -> b4 = true -> b1 && b2 && b3 && b4 = true.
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
Local Notation EV := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation hb := (hbE (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Lemma factsE :
  Z.of_nat p = 46 * a + 12 /\ 21 <= a /\ 15 * Z.of_nat p <= Lm /\ 1 <= Lm /\
  - 61 * Lm - 1540 * a - 480 <= 10 * z /\ z <= - 6 * Lm - 154 * a - 140 /\
  Lm <= EV /\ EV <= 30736 * Q /\ 3 * Lm + 1 <= Q /\ 1 <= Q /\ F = 4096 * Q /\ 3 * LN_ (2 * p + 4) + 1 = 1024 * Q.
Proof.
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. pose proof (lvE_La m0 l Hm He HN HL) as La.
  destruct (lvE_L m0 l Hm He HN HL) as (_ & _ & _ & F4 & HL1). destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1].
  destruct (EvE_bd m0 l Hm He HN HL) as [E0 E1]. destruct (lin3e69_step.F_Q m0 l ltac:(lia) HN HL) as [FQ LQ].
  assert (HQ : 4 ^ Z.of_nat p <= Q).
  { rewrite pow4_sq. assert (1 <= 4 ^ Z.of_nat p) by (apply (Z.pow_le_mono_r 4 0); lia). nia. }
  repeat split; try assumption; lia.
Qed.
Lemma hbE_val : Z.of_N hb = EV + 64 * z + 416 * Lm + 9072 * a + 2782.
Proof.
  destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & _). destruct (aE_val m0 l Hm He HN HL) as (EA & _).
  unfold hbE. rewrite EA. lia.
Qed.
Lemma FbT_val h : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N h ->
  Z.of_N (FbT p c k gA gB h) = - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N h.
Proof.
  intro Hh. destruct (numE m0 l Hm He HN HL) as (_ & _ & _ & _ & M5 & _ & _ & KD). unfold FbT. rewrite M5, KD. lia.
Qed.
Lemma bevE h : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N h -> bevB p c k gA gB h = true.
Proof.
  intro Hh. destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & _).
  destruct (numE m0 l Hm He HN HL) as (_ & _ & M3 & _ & M5 & _ & _ & KD).
  destruct (cstE m0 l Hm He HN HL) as (U0 & _ & _ & _ & _ & _ & _ & _ & T0 & _).
  pose proof (z_even m0 l Hm He HN HL) as ZE.
  unfold bevB. rewrite M3, M5, KD, U0, T0. apply and6.
  - apply Nat.leb_le. lia.
  - apply Z.leb_le. lia.
  - apply Z.leb_le. lia.
  - replace (- 16 * z - 102 * Lm - 2426 * a - 736) with (2 * (- 8 * z - 51 * Lm - 1213 * a - 368)) by ring. rewrite Z.even_mul. reflexivity.
  - apply Z.leb_le. lia.
  - apply Z.leb_le. lia.
Qed.
Lemma hb_ok : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N hb /\ Z.of_N (FbT p c k gA gB hb) = EV - 80 * a - 22 /\
  (4100 <= FbT p c k gA gB hb)%N.
Proof.
  destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & _). pose proof hbE_val as EH.
  assert (H0 : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N hb) by lia.
  pose proof (FbT_val hb H0) as EFb. split; [exact H0|]. split; lia.
Qed.
Theorem YzL_all : YzL p c k gA gB = 80 * a + 28.
Proof. destruct hb_ok as (_ & EFb & _). unfold YzL, YzF, YF. rewrite EFb. lia. Qed.
Theorem evC_all : lNA l <= WB p -> evC p c k gA gB (lNA l) 0 = true.
Proof.
  intro HNA. destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & _).
  destruct (numE m0 l Hm He HN HL) as (M1 & M2e & M3 & M4 & M5 & M6 & EG & KD).
  destruct (cstE m0 l Hm He HN HL) as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0 & W0 & W3 & KT & KDm & C1 & MR).
  destruct (levC m0 l ltac:(lia) HN HL) as (EUA & EUB & ECA & ECB & _ & _ & _ & EWA & EWB).
  destruct (lvE_L m0 l Hm He HN HL) as (L0 & _).
  destruct (z_closed m0 l ltac:(lia) HN HL 1%nat) as [ZA1 _]. destruct (z_closed m0 l ltac:(lia) HN HL 0%nat) as [ZA0 ZB0].
  change (16 ^ Z.of_nat 1) with 16 in ZA1. change (16 ^ Z.of_nat 0) with 1 in ZA0.
  destruct (aE_val m0 l Hm He HN HL) as (EA & _). destruct hb_ok as (H0 & _).
  pose proof HN as (Hp & HgA & HgB & HC).
  unfold evC. apply and14.
  - apply Nat.leb_le. lia.
  - apply Nat.leb_le. exact (kOf_ge2 m0 l ltac:(lia) HN HL).
  - apply Z.leb_le. exact HgA.
  - apply Z.leb_le. exact HgB.
  - exact HC.
  - apply lin3e63_step.kStop_affL.
  - exact (reentE m0 l Hm He HN HL).
  - apply Z.leb_le. rewrite M1. lia.
  - apply Z.leb_le. rewrite EWA, ECA, L0. lia.
  - apply Z.leb_le. rewrite M2e, EUB, L0. lia.
  - apply Z.leb_le. unfold mmemZ. rewrite M3, W0, C0. lia.
  - apply Z.leb_le. rewrite ECB, ZB0, L0. rewrite EWB, L0 in HNA. lia.
  - apply Z.leb_le. rewrite EA. lia.
  - exact (bevE hb H0).
Qed.
Theorem chC_all : chC p c k gA gB (WE m0) = true.
Proof.
  destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & _). destruct hb_ok as (H0 & EFb & H41).
  pose proof YzL_all as EY.
  unfold chC, WE. cbn [ek0 ej1 ejw eq0 eQ es ea1 em et2 ek0c ej]. apply and5.
  - exact (offAllE m0 l Hm He HN HL _ H41).
  - apply debB_lv.
  - apply Z.leb_le. rewrite EY. lia.
  - apply N.leb_le. lia.
  - exact (certW_lv m0 p _ (lev_p m0 l ltac:(lia) HN HL) EY).
Qed.
Theorem prefE t : F * F + 6 <= t ->
  evT p c k gA gB (WE m0) (Z.to_N t) = true /\ roomE p c k gA gB (Z.to_N t) = true.
Proof.
  intro Ht. destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & E1 & Q0 & Q1 & FQ & LQ).
  pose proof (sq_lb2 F Q FQ Q1) as SQ.
  destruct (aE_val m0 l Hm He HN HL) as (_ & ELf & ECo & EDb).
  destruct (statsE m0 p Hm (lev_p m0 l ltac:(lia) HN HL)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A10 & _).
  assert (EH : Z.of_N (Z.to_N t - 2) = t - 2) by (set (ff := F * F) in *; clearbody ff; lia).
  assert (H0 : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N (Z.to_N t - 2)).
  { rewrite EH. set (ff := F * F) in *. clearbody ff. lia. }
  pose proof (FbT_val _ H0) as EFb. rewrite EH in EFb.
  assert (H41 : (4100 <= FbT p c k gA gB (Z.to_N t - 2))%N) by (set (ff := F * F) in *; clearbody ff; lia).
  assert (EU : lin3e16_chk.U16c (2 * p + 4) 4 = 8 * LN_ (2 * p + 4) - 6 * Z.of_nat p - 12).
  { rewrite U16c_k by lia. rewrite A10. lia. }
  split.
  - unfold evT, WE. cbn [ek0 ej1 ejw]. apply and4.
    + apply N.leb_le. set (ff := F * F) in *. clearbody ff. lia.
    + exact (bevE _ H0).
    + exact (offAllE m0 l Hm He HN HL _ H41).
    + unfold ovfB. apply Z.leb_le. rewrite ELf, ECo, EFb. set (ff := F * F) in *. clearbody ff. lia.
  - unfold roomE, gsE, gF. rewrite ELf, ECo, EFb, EDb, EU. change (Z.of_nat 4) with 4.
    set (ff := F * F) in *. set (L2 := LN_ (2 * p + 4)) in *. clearbody ff L2.
    apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.
Lemma N15E_lb : 15 * (F * F) <= N15E p c k gA gB.
Proof.
  destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & E1 & Q0 & Q1 & FQ & LQ).
  destruct hb_ok as (_ & EFb & _). destruct (tailE m0 l Hm He HN HL) as (_ & _ & Eq & _ & _ & EGt & ESt).
  pose proof (qKz_p m0 l Hm He HN HL) as EK.
  unfold N15E, UcR, cntE. cbv zeta. rewrite YzL_all, EFb, Eq, EGt, ESt, EK, Z.pow_2_r.
  pose proof (ucr_lb (Z.of_nat (2 * p + 4) + 3) F ltac:(lia) ltac:(lia) ltac:(lia)) as HU.
  assert (HY : 0 <= F * (288 * a + 98)) by (apply Z.mul_nonneg_nonneg; lia).
  replace (30 * F * (80 * a + 28 - 8 * Z.of_nat p - 30)) with (- 30 * (F * (288 * a + 98))) by (rewrite Pa; ring).
  set (FF2 := F * F) in *. set (y := F * (288 * a + 98)) in *. set (u := 120 * (Z.of_nat (2 * p + 4) + 3) * (F + 1)) in *.
  set (f := F) in *. set (qq := Q) in *. set (ev := EV) in *. set (zz := z) in *. clearbody FF2 y u f qq ev zz. lia.
Qed.
Lemma tA_lbE : F * F + 6 <= tAzE l.
Proof. pose proof N15E_lb as H. unfold tAzE. set (n := N15E p c k gA gB) in *. set (FF2 := F * F) in *. clearbody n FF2. lia. Qed.
Theorem runE_all : lNA l <= WB p -> runE (S m0) (WE m0) l = true.
Proof.
  intro HNA. pose proof tA_lbE as HtA.
  assert (Htp : F * F + 6 <= tpzE (S m0) l).
  { unfold tpzE, lin3e67_step.eBz, lin3e67_step.eAz, aL. set (x := F * F) in *. clearbody x. lia. }
  destruct (prefE _ Htp) as [P1 R1]. destruct (prefE _ HtA) as [P2 R2].
  unfold runE. apply and6.
  - exact (evC_all HNA).
  - exact P1.
  - exact P2.
  - exact chC_all.
  - exact R1.
  - exact R2.
Qed.
End Real.
#[local] Unset Default Proof Using.
