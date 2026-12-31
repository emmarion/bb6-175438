(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d20_to_d32_climb.
From L3 Require Import d18_to_d26_hand.
From L3 Require Import b2_to_d1_level2 d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e22_aend_to_aend e22_to_e57_ev e25_to_e67_next
 e56_to_e71_step e63_to_e72_lev e68_to_e70_alg e72_climb_to_climb e74_to_e76_ev.
From L3 Require lin3d38_level0 lin3e16_child lin3e55_off.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e72_run.
Import lin3e16_child lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq lin3m3_beven lin3e55_off
 lin3e69_stop lin3e69_size lin3e70_chk lin3e72_num lin3e72_climb.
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
Local Notation EV := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (kOf l) (lgA l) (lgB l))).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation F := (FF (2 * lp l + 4)).
Lemma factsE :
  Z.of_nat p = 46 * a + 12 /\ 21 <= a /\ 60 * Z.of_nat p <= Lm /\ 1 <= Lm /\
  - 61 * Lm - 1540 * a - 480 <= 10 * z /\ z <= - 6 * Lm - 154 * a - 140 /\
  Lm <= EV /\ EV <= 300 * Q /\ 3 * Lm + 1 <= Q /\ 1 <= Q /\ F = 4096 * Q /\ 3 * LN_ (2 * p + 4) + 1 = 1024 * Q.
Proof.
  destruct (lvE_pa m0 l Hm He HL) as [Pa A21]. pose proof (lvE_La m0 l Hm He HL) as La.
  destruct (lvE_L m0 l Hm He HL) as (_ & _ & _ & F4 & HL1). destruct (z_bd m0 l Hm He HL) as [Z0 Z1].
  destruct (EvE_bd m0 l Hm He HL) as [E0 E1]. destruct (lin3e69_step.F_Q m0 l ltac:(lia) HL) as [FQ LQ].
  assert (HQ : 4 ^ Z.of_nat p <= Q).
  { rewrite pow4_sq. assert (1 <= 4 ^ Z.of_nat p) by (apply (Z.pow_le_mono_r 4 0); lia). nia. }
  repeat split; try assumption; lia.
Qed.
Lemma FbT_val h : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N h ->
  Z.of_N (FbT p k gA gB h) = - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N h.
Proof.
  intro Hh. destruct (numE m0 l Hm He HL) as (_ & _ & _ & _ & M5 & _ & _ & KD). unfold FbT. rewrite M5, KD. lia.
Qed.
Lemma bevE h : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N h ->
  Beven p (GBE p k gA gB) h (e2E p k gA gB) (st3E p k gA gB h).
Proof.
  intro Hh. destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & _).
  destruct (numE m0 l Hm He HL) as (_ & _ & M3 & _ & M5 & _ & _ & KD).
  destruct (cstE m0 l Hm He HL) as (U0 & _ & _ & _ & _ & _ & _ & _ & T0 & _).
  unfold Beven. cbv zeta. fold (st3E p k gA gB h). rewrite <- KdmE_eq, KD, M5, U0, T0.
  split; [lia|]. split; [reflexivity|]. rewrite M3. split; [lia|]. split; [lia|]. split; [|split; [reflexivity|lia]].
  replace (- 16 * z - 102 * Lm - 2426 * a - 736) with (2 * (- 8 * z - 51 * Lm - 1213 * a - 368)) by ring. rewrite Z.even_mul. reflexivity.
Qed.
Theorem evC_all : evC p k gA gB (lNA l).
Proof.
  pose proof (level_na _ _ HL) as HNA. destruct factsE as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & _).
  destruct (numE m0 l Hm He HL) as (M1 & M2e & M3 & M4 & M5 & M6 & EG & KD).
  destruct (cstE m0 l Hm He HL) as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0 & W0 & W3 & KT & KDm & MR).
  destruct (levC m0 l ltac:(clear - Hm;lia) HL) as (EUA & EUB & ECA & ECB & _ & EWA & EWB).
  destruct (lvE_L m0 l Hm He HL) as (L0 & _).
  destruct (z_closed m0 l ltac:(lia) HL 0%nat) as [ZA0 ZB0]. change (16 ^ Z.of_nat 0) with 1 in ZA0.
  destruct (level_num _ _ HL) as (Hp & HgA & HgB).
  unfold evC. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
  - clear - A21 Pa;lia.
  - exact (kOf_ge2 m0 l ltac:(lia) HL).
  - exact HgA.
  - exact HgB.
  - exact (kOf_aff m0 l ltac:(lia) HL).
  - rewrite M1. lia.
  - rewrite M2e, EUB, L0. lia.
  - unfold mmemZ. rewrite M3, W0, C0. lia.
  - rewrite ECB, ZB0, L0. rewrite EWB, L0 in HNA. lia.
  - exact (reentE m0 l Hm He HL).
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e72_run.

Module lin3e76_num.
Import lin3d25_comp lin3e23_seq lin3e65_const lin3e69_lci lin3e69_seq lin3m3_reent lin3e55_off lin3e56_memo lin3e63_step lin3e67_step lin3e70_chk
 lin3e72_run lin3e69_size lin3e72_lev lin3e74_cyc lin3e55_chk lin3e72_num lin3e72_climb.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Definition st1E (p : nat) (k : nat) (gA0 gB0 : Z) : Z :=
  lin3s2_train.stepZ (Uout (S (S p))) (lin3d25_comp.cA (S (S p))) (lin3s2_train.pw2 (S (S p)))
    (lin3d28_climb.cstep (S p) (eE p k gA0 gB0) (6 * lin3k_phi.Lp p)%nat) (6 * lin3b1_jump.LpN (p - 1)).
Definition G1E (p : nat) (k : nat) (gA0 gB0 : Z) : N := G1F p (st1E p k gA0 gB0).
#[local] Set Default Proof Using "All".
Section RealE.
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
Local Notation P := (4 ^ Z.of_nat (lp l)).
Local Notation X := (Z.of_N (visitX m0 (S (kOf l)))).
Local Notation M2 := (S (S (lp l))).
Local Notation G2 := (G2E (lp l) (kOf l) (lgA l) (lgB l)).
Local Notation st1 := (st1E (lp l) (kOf l) (lgA l) (lgB l)).
Local Notation G1 := (G1E (lp l) (kOf l) (lgA l) (lgB l)).
Local Notation EV1 := (EvEF (S (S (lp l))) (lp l - 1) (G1E (lp l) (kOf l) (lgA l) (lgB l))).
Local Notation EV2 := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (kOf l) (lgA l) (lgB l))).
Local Notation P1 := (lin3e22_fam.freshPrice (S (S (lp l))) (G1E (lp l) (kOf l) (lgA l) (lgB l))).
Lemma st1_val : st1 = 16 * z - 282 * Lm + 2070 * a + 502 /\ Z.of_N G1 = 16 * z + 102 * Lm + 2070 * a + 622.
Proof.
  destruct (cstE m0 l Hm He HL) as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0' & W0 & W3 & KT & KD & MR).
  destruct (eE_val m0 l Hm He HL) as [EE EG]. destruct (lvE_pa m0 l Hm He HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HL) as (L0 & L1 & L2 & F4 & HL1). destruct (z_bd m0 l Hm He HL) as [Z0 Z1].
  pose proof (lvE_La m0 l Hm He HL) as La.
  assert (S1 : st1 = 16 * z - 282 * Lm + 2070 * a + 502).
  { unfold st1E, lin3s2_train.stepZ, lin3d28_climb.cstep. rewrite EE, B1, W3, C3, Lp6_Z, N2Z.inj_mul, LpN_LN, L0. change (Z.of_N 6) with 6. lia. }
  split; [exact S1|]. unfold G1E, G1F. rewrite S1, U3. clear - La Pa Z0 Z1;lia.
Qed.
Lemma reent1 : Reent (S p) (GsF p k gA gB) (6 * lin3b1_jump.LpN p) (6 * lin3b1_jump.LpN (p - 1)) (eE p k gA gB) st1.
Proof.
  apply (reent_at m0 l Hm He HL). fold st1.
  destruct (cstE m0 l Hm He HL) as (_ & _ & _ & U3 & _). destruct (lvE_L m0 l Hm He HL) as (L0 & L1 & L2 & F4 & HL1).
  destruct (z_bd m0 l Hm He HL) as [Z0 Z1]. pose proof (lvE_La m0 l Hm He HL) as La. destruct (lvE_pa m0 l Hm He HL) as [Pa A21].
  rewrite (proj1 st1_val), U3. lia.
Qed.
(* The register that leaves the two tokens is visit k + 1. It has one letter more than the visits before, so its price is 4 X
   and a multiple of the size. *)
Lemma price1 : P1 = 4 * X + 94 * P.
Proof.
  destruct (frE m0 l Hm He HL) as [EF _]. destruct st1_val as [_ EG]. destruct (lvE_pa m0 l Hm He HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HL) as (_ & _ & _ & F4 & _). destruct (z_bd m0 l Hm He HL) as [Z0 _]. pose proof (lvE_La m0 l Hm He HL) as La.
  rewrite (visit_zA m0 l ltac:(lia) HL k). unfold lin3e22_fam.freshPrice. rewrite EF. replace (Z.of_nat (S M2)) with (Z.of_nat p + 3) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 3) with 64. lia.
Qed.
Theorem offAll1 g : arrivesF M2 (p - 1) G1 g.
Proof.
  apply arrives. destruct st1_val as [_ EG]. destruct (lvE_pa m0 l Hm He HL) as [Pa A21]. destruct (lvE_L m0 l Hm He HL) as (_ & _ & _ & F4 & HL1).
  destruct (z_bd m0 l Hm He HL) as [Z0 Z1]. pose proof (lvE_La m0 l Hm He HL) as La. assert (R : 4 ^ Z.of_nat (p - 1) <= P) by (apply Z.pow_le_mono_r; lia).
  split; [lia|]. split; [lia|]. split; [lia|]. rewrite price1. split; [|lia].
  replace (4 * X + 94 * P) with (2 * (2 * X + 47 * P)) by ring. rewrite Z.even_mul. reflexivity.
Qed.
(* The values of the last visit and of the stop behind it. *)
Lemma terminal_prices : EV1 = visitV m0 l (S k) /\ EV2 = 16 * EV1 + 8 * (P * (960 * a + 312)) + 76.
Proof.
  pose proof (lvE_p3 m0 l Hm He HL) as Hp. destruct (lvE_L m0 l Hm He HL) as (_ & _ & _ & F4 & _).
  pose proof (visit_price m0 l ltac:(lia) HL (S k)) as V. rewrite pow4_sq in V.
  assert (R : P = 4 * 4 ^ Z.of_nat (p - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  assert (E1 : 15 * EV1 = 15376 * (P * P) - 120 * (P * P1) - 76).
  { unfold EvEF. rewrite lin3e22_aend.exitV_15. replace (S (M2 + (p - 1)))%nat with (2 * p + 2)%nat by lia. rewrite double_power, pow4_sq, R. change (4 ^ Z.of_nat 2) with 16. ring. }
  assert (E2 : 15 * EV2 = 61696 * (P * P) - 480 * (P * lin3e22_fam.freshPrice M2 G2) - 76).
  { unfold EvEF. rewrite lin3e22_aend.exitV_15. replace (S (M2 + p))%nat with (2 * p + 3)%nat by lia. rewrite double_power, pow4_sq. change (4 ^ Z.of_nat 3) with 64. ring. }
  assert (P2 : lin3e22_fam.freshPrice M2 G2 = 16 * X - 8 * P - 240 * a - 78).
  { rewrite (proj1 (priceE m0 l Hm He HL)), (visit_zA m0 l ltac:(lia) HL k). lia. }
  rewrite price1 in E1. rewrite P2 in E2. clear - V E1 E2. lia.
Qed.
Theorem a1_val : aF M2 (p - 1) G1 = EV1 - 4 * X + 104 * Lm + 42.
Proof.
  destruct st1_val as [_ EG]. destruct (frE m0 l Hm He HL) as [_ EC]. destruct (lvE_pa m0 l Hm He HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HL) as (_ & _ & _ & F4 & _). rewrite (visit_zA m0 l ltac:(lia) HL k).
  unfold aF, cntE, qKz. replace (S (S (p - 1 - 1))) with p by lia. rewrite EC, EG. lia.
Qed.
Theorem g1_val Fb : gF M2 (p - 1) G1 Fb = Z.of_N Fb - EV1 - 6 * Z.of_nat p - 20.
Proof.
  pose proof (gbc m0 l ltac:(lia) HL) as GB.
  pose proof (lvE_p3 m0 l Hm He HL) as Hp.
  unfold gF, lifeF. replace (M2 + (p - 1) + 3)%nat with (2 * p + 4)%nat by lia.
  lia.
Qed.
Import lin3r_rules lin3e55_even.
Local Notation KAc := (map N.to_nat (lTkA l)).
(* THE LAST VISIT OF AN EVEN LEVEL overflows after one marker, and its row stands in front of the list of the level. *)
Theorem even_visit Fb G R : lvSt l -> gF M2 (p - 1) G1 Fb = Z.of_nat G ->
  lin3e23_body.SA p KAc (Z.to_nat gA) (Z.to_nat gB) k Fb R -[tm]->+
  lin3d38_level0.Barr0 (lin3s3_ret.returned (K1Z p k gA gB ++ KAc) ([S0]^^(Z.to_nat (aF M2 (p - 1) G1 - 2)) *> lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^G *> R)).
Proof.
  intros (HKA & _) GL.
  destruct (evC_all m0 l Hm He HL) as (Hp3 & Hk2 & HgA & HgB & HAff & HmR0 & HeBp & _ & HA & _).
  destruct (affine_facts p k gA gB _ _ Hp3 Hk2 HgA HgB HAff HA HmR0 HeBp) as (_ & EG & _).
  assert (Hov : ovfB M2 (p - 1) G1 Fb = true) by (unfold ovfB; apply Z.leb_le; unfold gF in GL; clear - GL; lia).
  pose proof reent1 as R1.
  pose proof (offOvf_ok M2 (p - 1) G1 Fb (offAll1 Fb) Hov) as O1. rewrite GL in O1.
  replace (p - 1 - 1)%nat with (p - 2)%nat in O1 by lia. replace (M2 + (p - 1) + 3)%nat with (2 * p + 4)%nat in O1 by lia.
  rewrite Nat2Z.id in O1.
  change G1 with (Z.to_N (Uout M2 + st1)) in O1 at 1.
  rewrite EG in R1. pose proof (even_row p Hp3 KAc (Z.to_nat gA) (Z.to_nat gB) HKA k (eE p k gA gB) Fb R st1 _ _ R1 O1) as W.
  exact W.
Qed.
End RealE.
#[local] Unset Default Proof Using.
End lin3e76_num.
