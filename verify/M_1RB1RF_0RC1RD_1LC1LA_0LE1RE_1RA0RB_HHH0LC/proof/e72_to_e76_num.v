(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_e30_gen c4_to_r14_win d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e0_to_e0_fastphi e22_aend_to_aend e22_to_e57_ev e25_to_e67_next
 e56_to_e71_step e63_to_e72_lev e68_to_e70_alg e68_to_e71_cert e70_to_e84_gen e72_climb_to_climb e74_to_e76_ev r_to_t_count.
From L3 Require lin3e75_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e72_run.
Import lin3e16_child lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3m3_beven
 lin3e55_off lin3e69_stop lin3e69_size lin3e65_child lin3e70_chk lin3e70_step lin3e71_cert lin3e71_step
 lin3e72_lev lin3e72_num lin3e72_climb.
Lemma and6 (b1 b2 b3 b4 b5 b6 : bool) : b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 = true.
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
Proof. destruct hb_ok as (_ & EFb & _). unfold YzL, YF. rewrite EFb. lia. Qed.
Theorem evC_all : lNA l <= WB p -> evC p c k gA gB (lNA l) 0.
Proof.
  intro HNA. destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & _).
  destruct (numE m0 l Hm He HN HL) as (M1 & M2e & M3 & M4 & M5 & M6 & EG & KD).
  destruct (cstE m0 l Hm He HN HL) as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0 & W0 & W3 & KT & KDm & C1 & MR).
  destruct (levC m0 l ltac:(clear - Hm;lia) HN HL) as (EUA & EUB & ECA & ECB & _ & _ & _ & EWA & EWB).
  destruct (lvE_L m0 l Hm He HN HL) as (L0 & _).
  destruct (z_closed m0 l ltac:(lia) HN HL 1%nat) as [ZA1 _]. destruct (z_closed m0 l ltac:(lia) HN HL 0%nat) as [ZA0 ZB0].
  change (16 ^ Z.of_nat 1) with 16 in ZA1. change (16 ^ Z.of_nat 0) with 1 in ZA0.
  destruct (aE_val m0 l Hm He HN HL) as (EA & _). destruct hb_ok as (H0 & _).
  pose proof HN as (Hp & HgA & HgB & HC).
  unfold evC. repeat split.
  - clear - A21 Pa;lia.
  - exact (kOf_ge2 m0 l ltac:(lia) HN HL).
  - exact HgA.
  - exact HgB.
  - exact HC.
  - exact (kOf_aff m0 l ltac:(lia) HN HL).
  - rewrite M1. lia.
  - rewrite M2e, EUB, L0. lia.
  - unfold mmemZ. rewrite M3, W0, C0. lia.
  - rewrite EWA, ECA, L0. lia.
  - rewrite ECB, ZB0, L0. rewrite EWB, L0 in HNA. lia.
  - exact (reentE m0 l Hm He HN HL).
  - rewrite EA. lia.
  - exact (bevE hb H0).
Qed.
Theorem chC_all : chC p c k gA gB.
Proof.
  destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & _). destruct hb_ok as (H0 & EFb & H41).
  pose proof YzL_all as EY. unfold chC. repeat split.
  - apply debB_lv.
  - rewrite EY. lia.
  - lia.
  - exact (offAllE m0 l Hm He HN HL _ H41).
  - exact (certW_lv m0 p _ (lev_p m0 l ltac:(lia) HN HL) EY).
Qed.
Lemma price_even : lin3e69_step.price_range F (tAzE l).
Proof.
  destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & E1 & Q0 & Q1 & FQ & LQ).
  unfold tAzE, N15E. rewrite YzL_all. apply lin3e69_step.table_price; [exact Pa|lia|lia|].
  destruct hb_ok as (_ & EFb & _). destruct (tailE m0 l Hm He HN HL) as (_ & _ & Eq & _ & _ & EGt & ESt).
  pose proof (qKz_p m0 l Hm He HN HL) as EK.
  unfold cntE. cbv zeta. rewrite EFb, Eq, EGt, ESt, EK. lia.
Qed.
Lemma tA_lbE : F * F + 6 <= tAzE l.
Proof. exact (proj1 price_even). Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e72_run.

Module lin3e76_num.
Import lin3k_phi lin3b1_jump lin3d25_window lin3e19_cert lin3s7_blk lin3e22_chk lin3e23_seq lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq
 lin3e35_kap lin3e36_deb lin3m3_reent lin3m3_beven lin3e55_off lin3e56_memo lin3e63_step lin3e67_step lin3e67_lock lin3e70_chk lin3e72_run
 lin3e69_size lin3e72_lev lin3e74_cyc lin3e22_aend lin3e55_chk lin3e72_num lin3e72_word lin3e72_climb lin3e69_stop.
Lemma EvEo15 q M h T :
  15 * EvEo q M h T = 30720 * (h + 1) * 4 ^ Z.of_nat (M + q - 2) + 256 * 16 ^ Z.of_nat q - 480 * 4 ^ Z.of_nat q * T - 76.
Proof.
  unfold EvEo. destruct (lin3e22_fam.p16_mod q) as [X E]. rewrite E. lia.
Qed.
Local Open Scope N_scope.
Definition yW (r : nat) : list ps := [pC; pC; pA] ++ rp pC pD (S r) ++ [pB].
Definition yV (r : nat) : list ps := [pA] ++ rp pC pD (S r) ++ [pB].
Lemma yW_len r : length (yW r) = (2 * r + 6)%nat.
Proof. unfold yW. rewrite !length_app, rp_len. cbn [length]. lia. Qed.
Lemma yW_Tv r : 15 * Tv (yW r) = 89344 * 16 ^ N.of_nat r + 56.
Proof.
  change (yW r) with ([pC; pC; pA; pC; pD] ++ rp pC pD r ++ [pB]).
  rewrite <- (N.add_0_r (15 * _)). apply pair_Tv; reflexivity.
Qed.
Lemma yV_ok r : gdb (pC :: yV r) = true /\ length (yV r) = (2 * r + 4)%nat /\ yW r = [pC] ++ pC :: yV r.
Proof.
  split; [|split; [|reflexivity]].
  - change (gdb (pC :: pA :: pC :: pD :: rp pC pD r ++ [pB]) = true).
    cbn [gdb]. rewrite (gdb_pair pC pD r [pB]) by reflexivity. reflexivity.
  - unfold yV. rewrite !length_app, rp_len. cbn [length]. lia.
Qed.
Local Open Scope Z_scope.
Definition st1E (p : nat) (c : cst) (k : nat) (gA0 gB0 : Z) : Z :=
  lin3s2_train.stepZ (UoN (S (S p))) (lin3d39_inst.cAN (S (S p))) (lin3s2_train.pw2 (S (S p)))
    (cstepN (S p) (eE p c k gA0 gB0) (6 * lin3e0_fastphi.LpF p)) (6 * lin3e0_fastphi.LpF (p - 1)).
Definition G1E (p : nat) (c : cst) (k : nat) (gA0 gB0 : Z) : N := G1F p (st1E p c k gA0 gB0).
#[local] Set Default Proof Using "All".
Section RealE.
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
Local Notation u := (4 ^ Z.of_nat (lp l - 1)).
Local Notation Fk := (16 ^ Z.of_nat (kOf l - 1)).
Local Notation st1 := (st1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation G1 := (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation EV1 := (EvEF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation EV2 := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation T0 := (T0F (S (S (lp l))) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Lemma atoms :
  4 ^ Z.of_nat p = 4 * u /\ 16 ^ Z.of_nat p = 16 * (u * u) /\ 3 * Lm + 1 = 4 * u /\ E = 16 * Fk /\
  u = 768 * (a * Fk) + 256 * Fk /\ 15 * z = - 22272 * Fk - 120 * u - 2310 * a - 678 /\
  65536 <= Fk /\ 21 <= a /\ Z.of_nat p = 46 * a + 12 /\ 15 * Z.of_nat p <= Lm.
Proof.
  destruct (ev_rt m0 l Hm He HN HL) as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. destruct (lvE_L m0 l Hm He HN HL) as (L0 & _ & _ & F4 & HL1).
  destruct (z15 m0 l Hm He HN HL) as (Z15 & ZP & _). pose proof (lvE_La m0 l Hm He HN HL) as La.
  pose proof (lvE_p3 m0 l Hm He HN HL) as Hp.
  assert (EP : 4 ^ Z.of_nat p = 4 * u).
  { replace (Z.of_nat p) with (Z.succ (Z.of_nat (p - 1))) by lia. apply Z.pow_succ_r. clear - A21 Hp Pa;lia. }
  assert (EE : E = 16 * Fk).
  { replace (Z.of_nat k) with (Z.succ (Z.of_nat (k - 1))) by (clear - Ek; lia). apply Z.pow_succ_r. lia. }
  assert (EF : 65536 <= Fk).
  { change 65536 with (16 ^ 4). apply Z.pow_le_mono_r; (first [clear - Em Ek Kp A4 Pa;lia | clear; lia | lia]). }
  split; [exact EP|]. split; [rewrite pow4_sq, EP; ring|]. split; [(clear - EP F4 Hp;lia)|]. split; [exact EE|].
  rewrite EE in ZP, Z15. replace ((3 * a + 1) * (16 * Fk)) with (48 * (a * Fk) + 16 * Fk) in ZP by ring.
  set (af := a * Fk) in *. set (ff := Fk) in *. set (uu := u) in *. set (zz := z) in *. clearbody af ff uu zz.
  repeat split; (clear - A21 EF EP F4 La Pa Z15 ZP;lia).
Qed.
Lemma bnds :
  16384 * (u * Fk) <= u * u /\ 50000000 * (u * a) <= u * u /\ 1000000000 * u <= u * u /\ 0 <= u * Fk /\ 0 <= u * a /\
  1000000000 <= u /\ 768 * (u * (a * Fk)) + 256 * (u * Fk) = u * u /\ 16384 * Fk <= u /\ 50000000 * a <= u.
Proof.
  destruct atoms as (_ & _ & _ & _ & A5 & _ & A7 & A8 & _).
  set (uu := u) in *. set (ff := Fk) in *. set (aa := a) in *. clearbody uu ff aa.
  assert (AF : 21 * ff <= aa * ff) by (apply mul_ge21; lia).
  assert (AF2 : 65536 * aa <= aa * ff) by nia.
  assert (M1 : 0 <= uu * (uu - 16384 * ff)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M2 : 0 <= uu * (uu - 50000000 * aa)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M3 : 0 <= uu * (uu - 1000000000)) by (apply Z.mul_nonneg_nonneg; lia).
  repeat split; lia.
Qed.
Lemma st1_val : st1 = 16 * z - 282 * Lm + 2070 * a + 502 /\ Z.of_N G1 = 16 * z + 102 * Lm + 2070 * a + 622.
Proof.
  destruct (cstE m0 l Hm He HN HL) as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0' & W0 & W3 & KT & KD & C1 & MR).
  destruct (eE_val m0 l Hm He HN HL) as [EE EG]. destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1). destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1].
  pose proof (lvE_La m0 l Hm He HN HL) as La.
  assert (S1 : st1 = 16 * z - 282 * Lm + 2070 * a + 502).
  { unfold st1E, lin3s2_train.stepZ, cstepN. rewrite EE, B1, W3, C3, !N2Z.inj_mul, !LpF_Z, L0. change (Z.of_N 6) with 6. lia. }
  split; [exact S1|]. unfold G1E, G1F. rewrite S1, U3. clear - La Pa Z0 Z1;lia.
Qed.
Lemma reent1 : reentChk (S p) (GsF p c k gA gB) (6 * lin3e0_fastphi.LpF p) (6 * lin3e0_fastphi.LpF (p - 1)) = Some (eE p c k gA gB, st1).
Proof.
  destruct (climbE m0 l Hm He HN HL) as [x Hx].
  destruct (cstE m0 l Hm He HN HL) as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0' & W0 & W3 & KT & KD & C1 & MR).
  destruct (eE_val m0 l Hm He HN HL) as [EE EG]. destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1). destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1].
  pose proof (lvE_La m0 l Hm He HN HL) as La. destruct st1_val as [S1 _].
  assert (E1 : cstepN (S p) (eE p c k gA gB) (6 * lin3e0_fastphi.LpF p) = 4 * z + 24 * Lm + 414 * a + 124).
  { unfold cstepN. rewrite EE, B1, N2Z.inj_mul, LpF_Z, L0. cbn [Z.of_N]. clear - Pa;lia. }
  unfold reentChk. cbv zeta. fold (eE p c k gA gB). rewrite Hx. fold st1.
  rewrite E1, T3, U3.
  replace (4 * z + 24 * Lm + 414 * a + 124 <=? - (3 * Z.of_nat p + 8)) with true by (symmetry; apply Z.leb_le; lia).
  replace (Z.even (4 * z + 24 * Lm + 414 * a + 124)) with true.
  2: { symmetry. replace (4 * z + 24 * Lm + 414 * a + 124) with (2 * (2 * z + 12 * Lm + 207 * a + 62)) by ring. rewrite Z.even_mul. reflexivity. }
  replace (0 <=? st1 + (384 * Lm + 120)) with true by (symmetry; apply Z.leb_le; rewrite S1; lia).
  reflexivity.
Qed.
Lemma tail1 : T0 = 90 * Lm - 16 * z - 2208 * a - 610 /\ (T0 mod 4 =? 0) = true /\
  tailF M2 (p - 1) G1 = mkTl (p - 1) M2 T0 G1 (2 + Z.of_N (lin3s7_blk.cellsW (frW M2))).
Proof.
  destruct (frE m0 l Hm He HN HL) as [EF EC]. destruct st1_val as [_ EG]. destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HN HL) as (_ & _ & _ & _ & HL1). destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1].
  pose proof (lvE_La m0 l Hm He HN HL) as La.
  assert (ET : T0 = 90 * Lm - 16 * z - 2208 * a - 610) by (unfold T0F; rewrite EF; lia).
  assert (EM : (T0 mod 4 =? 0) = true) by (apply Z.eqb_eq; destruct atoms as (_ & _ & A3 & _); lia).
  split; [exact ET|]. split; [exact EM|]. unfold tailF. cbv zeta. rewrite EM. reflexivity.
Qed.
Lemma T15 : 15 * T0 = 3720 * u + 356352 * Fk + 3840 * a + 1248.
Proof. destruct tail1 as (ET & _). destruct atoms as (_ & _ & A3 & _ & _ & A6 & _). rewrite ET. lia. Qed.
(* The first even landing reads the next counter value shifted by
   one digit. The added high term lies outside the window. *)
Lemma tail1_state : T0 = 4 * Z.of_N (visitX m0 (S k)) + 120 * u.
Proof.
  destruct tail1 as [T _]. destruct atoms as (_ & _ & L & _).
  rewrite (visit_last m0 l ltac:(lia) HN HL). lia.
Qed.
Theorem offAll1 g : (4100 <= g)%N -> arrivesF M2 (p - 1) G1 g.
Proof.
  intro Hg. destruct tail1 as (ET & EM & _). destruct st1_val as [_ EG].
  destruct (win_size m0 l ltac:(lia) HN HL) as [WS WP].
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. destruct (lvE_L m0 l Hm He HN HL) as (_ & _ & _ & F4 & HL1).
  destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1]. pose proof (lvE_La m0 l Hm He HN HL) as La.
  assert (HT0 : 0 <= T0) by (rewrite tail1_state; lia).
  refine (direct_window M2 (p-1) (m0+5) (S (m0+5)) G1 g EM ltac:(lia) ltac:(lia)
            ltac:(lia) ltac:(lia) HT0 _ _ _ _ Hg).
  - apply N2Z.inj_le. rewrite N2Z.inj_mul, N2Z.inj_mul, p4_NZ, Z2N.id by assumption.
    cbn [Z.of_N]. rewrite tail1_state. lia.
  - apply N2Z.inj_lt. rewrite p4_NZ, Z2N.id by assumption.
    replace (Z.of_nat (S M2)) with (Z.of_nat p + 3) by lia.
    rewrite Z.pow_add_r, F4 by lia. change (4 ^ 3) with 64. lia.
  - assert (T : Z.to_N T0 = (4 * visitX m0 (S k) + 120 * 4 ^ N.of_nat (p - 1))%N).
    { apply N2Z.inj. rewrite Z2N.id by lia. rewrite tail1_state, N2Z.inj_add, !N2Z.inj_mul, p4_NZ. reflexivity. }
    rewrite T, (leading_units m0 l ltac:(lia) HN HL) by lia.
    apply (lin3e75_word.shifted_window p (m0+5)), lin3e75_word.positive_visit.
    + unfold lin3e75_word.Base. lia.
    + lia.
    + lia.
    + rewrite Nat.odd_add. unfold Nat.odd. rewrite He. reflexivity.
    + lia.
  - lia.
Qed.
Lemma EV1_eq : EV1 = EvEo (p - 1) M2 0 T0.
Proof. destruct tail1 as (_ & _ & ETl). unfold EvEF. cbv zeta. rewrite ETl. reflexivity. Qed.
Lemma EV2_eq : EV2 = EvEo (p - 1) (S M2) 0 (- 256 * z - 870 * Lm - 36288 * a - 10842).
Proof. destruct (tailE m0 l Hm He HN HL) as (_ & _ & Eq & EMt & ETt & _). unfold EvEF. cbv zeta. rewrite Eq, EMt, ETt. reflexivity. Qed.
Lemma pw_2p1 : 4 ^ Z.of_nat (M2 + (p - 1) - 2) = 4 * (u * u) /\ 4 ^ Z.of_nat (S M2 + (p - 1) - 2) = 16 * (u * u) /\ 16 ^ Z.of_nat (p - 1) = u * u.
Proof.
  pose proof (lvE_p3 m0 l Hm He HN HL) as Hp. split; [|split].
  - replace (M2 + (p - 1) - 2)%nat with (2 * (p - 1) + 1)%nat by lia. rewrite double_power. reflexivity.
  - replace (S M2 + (p - 1) - 2)%nat with (2 * (p - 1) + 2)%nat by lia. rewrite double_power. reflexivity.
  - apply pow4_sq.
Qed.
Lemma terminal_prices : EV1 = visitV m0 l (S k) /\
  EV2 = 16 * EV1 + 32 * u * (960 * a + 312) + 76.
Proof.
  destruct pw_2p1 as (P1 & P2 & P3). destruct atoms as (A1 & A2 & A3 & _).
  pose proof (EvEo15 (p - 1) M2 0 T0) as E1. rewrite P1, P3, <- EV1_eq in E1.
  split.
  - pose proof (visit_price m0 l ltac:(lia) HN HL (S k)) as V.
    rewrite A1, A2 in V. rewrite tail1_state in E1. lia.
  - set (T := - 256 * z - 870 * Lm - 36288 * a - 10842).
    pose proof (EvEo15 (p - 1) (S M2) 0 T) as E2. rewrite P2, P3 in E2.
    assert (D : T = 16 * T0 - 3080 * u - 960 * a - 312) by (unfold T; destruct tail1; lia).
    rewrite EV2_eq. fold T. rewrite D in E2 |- *. lia.
Qed.
Theorem EV1_15 : 15 * EV1 = 4096 * (u * u) - 11403264 * (u * Fk) - 122880 * (u * a) - 39936 * u - 76.
Proof.
  destruct pw_2p1 as (P1 & _ & P3). rewrite EV1_eq. pose proof (EvEo15 (p - 1) M2 0 T0) as E1.
  rewrite P1, P3 in E1. pose proof (f_equal (Z.mul u) T15). lia.
Qed.
Theorem EV2_15 : 15 * EV2 = 65536 * (u * u) - 182452224 * (u * Fk) - 1505280 * (u * a) - 489216 * u - 76.
Proof. destruct terminal_prices. pose proof EV1_15. lia. Qed.
Lemma EV_bds : 3000 * (u * u) <= 15 * EV1 /\ 15 * EV1 <= 4096 * (u * u) /\ 50000 * (u * u) <= 15 * EV2 /\ 15 * EV2 <= 65536 * (u * u).
Proof.
  pose proof EV1_15 as E1. pose proof EV2_15 as E2. destruct bnds as (B1 & B2 & B3 & B4 & B5 & B6 & _).
  lia.
Qed.
Lemma factsR :
  Z.of_nat p = 46 * a + 12 /\ 21 <= a /\ 15 * Z.of_nat p <= Lm /\ 1 <= Lm /\
  - 61 * Lm - 1540 * a - 480 <= 10 * z /\ z <= - 6 * Lm - 154 * a - 140 /\ 3 * Lm + 1 = 4 * u /\
  1000 * Lm <= EV1 /\ 1000 * Lm <= EV2.
Proof.
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. pose proof (lvE_La m0 l Hm He HN HL) as La.
  destruct (lvE_L m0 l Hm He HN HL) as (_ & _ & _ & F4 & HL1). destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1].
  destruct atoms as (_ & _ & A3 & _). destruct bnds as (_ & _ & B3 & _ & _ & B6 & _). destruct EV_bds as (V1 & _ & V2 & _).
  set (uu := u * u) in *. set (u1 := u) in *. set (e1 := EV1) in *. set (e2 := EV2) in *. clearbody uu u1 e1 e2.
  repeat split; try assumption; lia.
Qed.
Theorem a1_val : aF M2 (p - 1) G1 = EV1 + 16 * z + 104 * Lm + 2208 * a + 682.
Proof.
  destruct tail1 as (_ & _ & ETl). destruct st1_val as [_ EG]. destruct (frE m0 l Hm He HN HL) as [_ EC].
  pose proof (qKz_p m0 l Hm He HN HL) as EK. destruct factsR as (Pa & _).
  unfold aF. cbv zeta. fold EV1. rewrite ETl. cbn [tq tM tT tG tS]. rewrite EK, EC, EG. lia.
Qed.
Local Notation h1 := (Z.to_N (aF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)) - 2)).
Lemma h1_ok : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N h1 /\
  Z.of_N (FbT p c k gA gB h1) = EV1 - 48 * z - 312 * Lm - 6944 * a - 2124 /\ (4100 <= FbT p c k gA gB h1)%N.
Proof.
  destruct factsR as (Pa & A21 & La & HL1 & Z0 & Z1 & _ & E1 & _). pose proof a1_val as EA.
  assert (H0 : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N h1) by lia.
  pose proof (FbT_val m0 l Hm He HN HL h1 H0) as EFb. split; [exact H0|]. split; lia.
Qed.
Theorem Y_val g : Z.of_N g = EV1 - 48 * z - 312 * Lm - 6944 * a - 2124 ->
  15 * YF M2 p G2 g = 61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u - 1069056 * Fk - 6720 * a - 2184.
Proof.
  intro Eg. pose proof EV1_15 as E1. pose proof EV2_15 as E2. destruct atoms as (_ & _ & A3 & _ & _ & A6 & _).
  assert (EY : YF M2 p G2 g = EV2 - EV1 + 48 * z + 312 * Lm + 6944 * a + 2128) by (unfold YF; lia).
  rewrite EY.
  set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (u1 := u) in *.
  set (e1 := EV1) in *. set (e2 := EV2) in *. clearbody uu uf ua u1 e1 e2. lia.
Qed.
Lemma Yeven_range Y :
  15 * Y = 61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u - 1069056 * Fk - 6720 * a - 2184 ->
  let P := 4 ^ Z.of_nat p in 145 * (P * P) <= Y <= 512 * (P * P).
Proof.
  intro Y15. destruct bnds as (B1 & B2 & B3 & B4 & B5 & B6 & _ & B8 & B9).
  destruct atoms as (A1 & _ & _ & _ & _ & _ & A7 & A8 & _).
  cbv zeta. rewrite A1. replace (4 * u * (4 * u)) with (16 * (u * u)) by ring. lia.
Qed.
Lemma Yeven_word Y :
  15 * Y = 61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u - 1069056 * Fk - 6720 * a - 2184 ->
  exists r, (m0 = 2 * r)%nat /\ passWord (2 * p + 4) Y pD (yW r).
Proof.
  intro Y15.
  destruct (ev_rt m0 l Hm He HN HL) as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (win_size m0 l ltac:(lia) HN HL) as [WS WP].
  assert (B : 0 <= Y < 4 ^ Z.of_nat (2 * p + 5)).
  { pose proof (Yeven_range _ Y15) as YR. cbv zeta in YR.
    rewrite double_power. clear - YR. lia. }
  assert (HC : (Z.to_N Y mod 4 ^ N.of_nat (S (2 * r + 6)))%N = Tv (yW r)).
  { apply cong_mod; [exact (proj1 B) | apply yW_len |].
    pose proof (yW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : (4 ^ Z.of_nat (S (2 * r + 6)) = 16384 * 16 ^ Z.of_nat r)%Z).
    { replace (Z.of_nat (S (2 * r + 6))) with (2 * Z.of_nat r + 7)%Z by (clear; lia). rewrite Z.pow_add_r, Z.pow_mul_r by (clear; lia). change (4 ^ 2)%Z with 16%Z. change (4 ^ 7)%Z with 16384%Z. ring. }
    replace (15 * (Y - Z.of_N (Tv (yW r))))%Z with
      (u * (61440 * u - 171048960 * Fk - 1382400 * a - 448800) + (- 1069056) * Fk + (-6) * 4 ^ Z.of_nat (S (2 * r + 6)))%Z.
    2: { rewrite EP. replace (u * (61440 * u - 171048960 * Fk - 1382400 * a - 448800))%Z
           with (61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u)%Z by ring.
         clear - Y15 HT A4. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|].
    - apply Z.divide_mul_l. apply p4_dvd. clear - Em Hr Ek Ht Kp WP. lia.
    - apply Z.divide_mul_r. rewrite p16_4. apply p4_dvd. clear - Em Hr Ek Ht Kp WP. lia.
    - apply Z.divide_mul_r. apply Z.divide_refl. }
  destruct (yV_ok r) as (GV & _ & EW). exists r. split; [exact Em|].
  eapply passWord_read; [reflexivity| |apply yW_len| | |exact HC].
  - rewrite EW. apply NF_app. split; [repeat constructor|exact (proj1 (gdb_ok _ GV))].
  - clear - Em Hr Ek Ht Kp WP. lia.
  - replace (S (2 * p + 4)) with (2 * p + 5)%nat by lia.
    change (Z.of_N (tdg pD)) with 0. clear - B. lia.
Qed.
Theorem passE g : Z.of_N g = EV1 - 48 * z - 312 * Lm - 6944 * a - 2124 -> passB M2 p (m0 + 5) G2 g = true.
Proof.
  intro Eg. destruct (Yeven_word _ (Y_val g Eg)) as (r & Em & R).
  destruct (yV_ok r) as (G & L & E). rewrite E in R.
  destruct (win_size m0 l ltac:(lia) HN HL) as [W _]. unfold passB.
  replace (M2 + p + 3)%nat with (S (2 * p + 4)) by lia.
  replace (2 * p + 5)%nat with (S (2 * p + 4)) in W by lia.
  apply (passWord_ok _ (m0 + 5) _ _ _ _ _ g R G ltac:(discriminate) ltac:(lia) W).
  destruct factsR as (Pa & A21 & La & HL1 & Z0 & Z1 & _ & V1 & _).
  clear - Eg La Pa A21 Z0 Z1 V1 HL1. lia.
Qed.
Theorem g1_val Fb : gF M2 (p - 1) G1 Fb = Z.of_N Fb - EV1 - 6 * Z.of_nat p - 20.
Proof.
  pose proof (gbc m0 l ltac:(lia) HN HL) as GB. unfold KfL in GB. cbn [gBv cOvv] in GB.
  pose proof (lvE_p3 m0 l Hm He HN HL) as Hp.
  unfold gF, lifeF. replace (M2 + (p - 1) + 3)%nat with (2 * p + 4)%nat by lia. lia.
Qed.
Import lin3r_rules lin3r_round lin3t_round lin3e55_even lin3e25_body lin3e71_step lin3e0_fastphi.
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation a1 := (aF M2 (p - 1) G1).
(* The first pass consumes four cells of the known gap and leaves G.
   The next register is determined by the two reentries, with no
   remaining dependence on the incoming gap. *)
Theorem evenE Fb G R : RealL m0 l -> (4100 <= Fb)%N ->
  gF M2 (p - 1) G1 Fb = 4 + Z.of_N G -> debc (2*p+3) = 4%nat -> Fin R ->
  StopZ p c k gA gB Fb KAc R -[tm]->+
  cfgR (ls (ls (LAZ p k gA gB KAc) [2; 3 + Z.to_nat (mRE p c k gA gB)]%nat)
     (toksF M2 p G2 (Fb2F p (st3E p c k gA gB h1))))
    2 (enc (phiO (2*p+3) (2*Lp (2*p+3)-2))) ([S0]^^(N.to_nat G) *> R).
Proof.
  intros ((HKA & HKB & MA & MB & _) & _ & _ & HNA) HFb41 GL CC HR. specialize (MB O).
  destruct (evC_all m0 l Hm He HN HL HNA) as
    (Hp3 & Hk2 & HgA & HgB & HC & HAff & HmR0 & HeBp & Hmm0 & HNB & HA & R2 & _).
  destruct (affine_facts p c k gA gB _ _ _ Hp3 Hk2 HgA HgB HC HAff HNB HA HmR0 HeBp)
    as (EmR & HAm & HGs & EGs & HNB' & HBm & HBs & HGB & HNA').
  destruct factsR as (Pa & A21 & La & HL1 & Z0 & Z1 & A3 & V1 & V2).
  destruct h1_ok as (H0 & EFb & H41). pose proof a1_val as EA.
  destruct bnds as (_ & _ & _ & _ & _ & B6 & _).
  destruct (bevB_ok p c k gA gB h1 (bevE m0 l Hm He HN HL h1 H0)) as [BE _].
  assert (Hov : ovfB M2 (p - 1) G1 Fb = true).
  { unfold ovfB. apply Z.leb_le. unfold gF in GL. clear - GL; lia. }
  replace (N.to_nat G) with (Z.to_nat (gF M2 (p - 1) G1 Fb) - 4)%nat by (clear - GL; lia).
  pose proof (even_stop p Hp3 KAc KBc (Z.to_nat gA) (Z.to_nat gB) (Z.to_nat (lNA l)) O HKA HKB k ltac:(lia)
      (GsF p c k gA gB) Fb (eE p c k gA gB) st1 (st2E p c k gA gB) a1 (Z.to_nat (gF M2 (p - 1) G1 Fb))
      (GBE p c k gA gB) (e2E p c k gA gB) (st3E p c k gA gB h1) 4%nat
      (toksF M2 p G2 (Fb2F p (st3E p c k gA gB h1)))) as HE.
  cbv zeta in HE. rewrite EmR in HE. unfold StopCfg, EvenEnd, LA in HE. rewrite EmR, EGs in HE.
  apply HE; clear HE; try assumption.
  - rewrite <- EGs. exact HGs.
  - rewrite <- !LpF_eq. exact reent1.
  - pose proof (offOvf_ok M2 (p - 1) G1 Fb (offAll1 Fb HFb41) Hov) as HO.
    replace (p - 1 - 1)%nat with (p - 2)%nat in HO by lia.
    replace (M2 + (p - 1) + 3)%nat with (2 * p + 4)%nat in HO by lia.
    rewrite <- UoN_eq. exact HO.
  - rewrite EA. clear - A3 B6 La Pa V1 Z0 Z1 A21 HL1; lia.
  - lia.
  - rewrite <- LpF_eq.
    replace (N.of_nat (S (lin3s2_train.mmem (p - 1) (e2E p c k gA gB)))) with (hME p c k gA gB); [exact R2|].
    unfold hME, hMzF. rewrite <- (mmemZ_eq (p - 1) _) by lia. lia.
  - pose proof (offPass_ok M2 p (m0+5) G2 (FbT p c k gA gB h1) (2 * p + 3)
      (offAllE m0 l Hm He HN HL _ H41) (passE _ EFb) (debB_all (2*p+3)%nat ltac:(lia)) ltac:(lia) ltac:(lia)) as HO.
    rewrite FbT_eq, CC in HO. rewrite <- UoN_eq, <- lin3m2_rcfg.KdF_eq, Z_nat_N. exact HO.
  - clear - GL; lia.
Qed.
End RealE.
#[local] Unset Default Proof Using.
End lin3e76_num.
