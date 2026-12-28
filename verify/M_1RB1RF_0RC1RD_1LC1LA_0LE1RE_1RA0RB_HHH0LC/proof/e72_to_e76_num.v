(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_e30_gen d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e0_to_e0_fastphi e22_to_e57_ev e25_to_e67_next e29_to_e55_aoff
 e56_to_e71_step e63_to_e72_lev e68_to_e70_alg e68_to_e71_cert e70_to_e84_gen e72_climb_to_climb e74_to_e76_ev.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e72_run.
Import lin3e16_child lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3m3_beven
 lin3e55_off lin3e69_stop lin3e69_size lin3e65_child lin3e68_even lin3e70_child lin3e70_chk lin3e70_step lin3e70_real lin3e71_cert lin3e71_step
 lin3e72_lev lin3e72_num lin3e72_climb.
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
  destruct (levC m0 l ltac:(clear - Hm;lia) HN HL) as (EUA & EUB & ECA & ECB & _ & _ & _ & EWA & EWB).
  destruct (lvE_L m0 l Hm He HN HL) as (L0 & _).
  destruct (z_closed m0 l ltac:(lia) HN HL 1%nat) as [ZA1 _]. destruct (z_closed m0 l ltac:(lia) HN HL 0%nat) as [ZA0 ZB0].
  change (16 ^ Z.of_nat 1) with 16 in ZA1. change (16 ^ Z.of_nat 0) with 1 in ZA0.
  destruct (aE_val m0 l Hm He HN HL) as (EA & _). destruct hb_ok as (H0 & _).
  pose proof HN as (Hp & HgA & HgB & HC).
  unfold evC. apply and14.
  - apply Nat.leb_le. clear - A21 Pa;lia.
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
  { rewrite U16c_k by (clear - A21 EH FQ Ht LQ Pa SQ;lia). rewrite A10. lia. }
  split.
  - unfold evT, WE. cbn [ek0 ej1 ejw]. apply and4.
    + apply N.leb_le. set (ff := F * F) in *. clearbody ff. lia.
    + exact (bevE _ H0).
    + exact (offAllE m0 l Hm He HN HL _ H41).
    + unfold ovfB. apply Z.leb_le. rewrite ELf, ECo, EFb. set (ff := F * F) in *. clearbody ff. clear - E1 EFb EH ELf H41 Ht LQ La Pa Q0 SQ Z0 Z1;lia.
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
End lin3e72_run.

Module lin3e76_num.
Import lin3k_phi lin3b1_jump lin3d25_window lin3e19_cert lin3s7_blk lin3e22_chk lin3e23_seq lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq
 lin3e35_kap lin3e36_deb lin3m3_reent lin3m3_beven lin3e55_off lin3e56_memo lin3e63_step lin3e67_step lin3e67_lock lin3e70_chk lin3e72_run
 lin3e69_size lin3e72_lev lin3e74_cyc lin3e55_aoff lin3e55_chk lin3e72_num lin3e72_word lin3e72_climb lin3e69_stop.
Lemma evenChk_intro p c k gA0 gB0 Fb NA NB W e st1 e2 st3 st2 :
  Nat.leb 3 p && Nat.leb 2 k && (0 <=? gA0) && (0 <=? gB0) && cstOK p c && affL p c k (gA0 - cUA c) (gB0 - cUB c) = true ->
  reentChk (S p) (GsF p c k gA0 gB0) (6 * lin3e0_fastphi.LpF p) (6 * lin3e0_fastphi.LpF (p - 1)) = Some (e, st1) ->
  offAllB (S (S p)) (p - 1) (k0a W) (j1a W) (jwa W) (G1F p st1) Fb && ovfB (S (S p)) (p - 1) (G1F p st1) Fb &&
     (5 <=? aF (S (S p)) (p - 1) (G1F p st1)) && (0 <=? mRzF p e) && (NB <=? WA p - cCA c - 3 * zA p c gA0 gB0 1) &&
     (0 <=? eBpF p c k gA0 gB0 e + cUB c) = true ->
  bevenChk p (GBF p c k gA0 gB0 e) (Z.to_N (aF (S (S p)) (p - 1) (G1F p st1) - 2)) = Some (e2, st3) ->
  (0 <=? mmemZ (p - 1) e2) && (NA <=? WB p - cCB c - 3 * zB p c gA0 gB0 0) = true ->
  reentChk (S p) (GsF p c k gA0 gB0) (6 * lin3e0_fastphi.LpF p) (Z.to_N (hMzF p e2)) = Some (e, st2) ->
  offAllB (S (S p)) p (k0b W) (j1b W) (jwb W) (G1F p st2) (Fb2F p st3) && passB (S (S p)) p (jpp W) (G1F p st2) (Fb2F p st3) &&
     debB (2 * p + 3) && (Z.of_nat (ccF p) <=? gF (S (S p)) (p - 1) (G1F p st1) Fb) = true ->
  evenChk p c k gA0 gB0 Fb NA NB W =
  Some (mkOut e st1 (aF (S (S p)) (p - 1) (G1F p st1)) (gF (S (S p)) (p - 1) (G1F p st1) Fb) e2 st3 st2).
Proof.
  intros H0 H1 H2 H3 H4 H5 H6. unfold evenChk. rewrite H0. cbn [negb]. rewrite H1, H2. cbn [negb]. rewrite H3, H4. cbn [negb].
  rewrite H5, Z.eqb_refl. cbn [andb]. rewrite H6. reflexivity.
Qed.
Lemma p16m1 n : exists X, 16 ^ Z.of_nat n = 15 * X + 1.
Proof.
  induction n as [|n [X E]]; [exists 0; reflexivity|]. exists (16 * X + 1).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r, E by lia. ring.
Qed.
Lemma EvEo15 q M h T :
  15 * EvEo q M h T = 30720 * (h + 1) * 4 ^ Z.of_nat (M + q - 2) + 256 * 16 ^ Z.of_nat q - 480 * 4 ^ Z.of_nat q * T - 76.
Proof.
  unfold EvEo. destruct (p16m1 q) as [X E]. rewrite E.
  set (A := 4 ^ Z.of_nat (M + q - 2)). set (B := 4 ^ Z.of_nat q).
  replace (30720 * (h + 1) * A + 256 * (15 * X + 1) - 480 * B * T - 76) with ((2048 * (h + 1) * A + 256 * X + 12 - 32 * B * T) * 15) by ring.
  rewrite Z.div_mul by lia. ring.
Qed.
Lemma and9 (b1 b2 b3 b4 b5 b6 b7 b8 b9 : bool) :
  b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true -> b7 = true -> b8 = true -> b9 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 = true.
Proof. intros. subst. reflexivity. Qed.
Local Open Scope N_scope.
Lemma Tv_CD t : 15 * Tv (rp pC pD t) + 16 = 16 * 16 ^ N.of_nat t.
Proof.
  induction t as [|t IH]; [reflexivity|]. cbn [rp Tv tdg length]. rewrite rp_len.
  replace (N.of_nat (S (S (2 * t)))) with (N.of_nat (2 * t) + 2) by lia.
  rewrite N.pow_add_r, p4_2. rewrite (Nat2N.inj_succ t), N.pow_succ_r'. change (4 ^ 2) with 16. lia.
Qed.
Lemma gdb_rpCD t v : gdb v = true -> gdb (rp pC pD t ++ v) = true.
Proof. intro H. induction t as [|t IH]; [exact H|]. cbn [rp app]. cbn [gdb]. rewrite IH. reflexivity. Qed.
Definition aW (r : nat) : list ps := [pA; pD; pA] ++ rp pB pD (S (S r)).
Definition aV (r : nat) : list ps := [pA] ++ rp pB pD (S (S r)).
Lemma aW_Tv r : 15 * Tv (aW r) + 32 = 791552 * 16 ^ N.of_nat r.
Proof.
  unfold aW. pose proof (Tv_BD (S (S r))) as A0. rewrite Tv_app, rp_len, p4_2.
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in *.
  change (Tv [pA; pD; pA]) with 204. lia.
Qed.
Lemma aV_ok r : gdb (pD :: aV r) = true /\ length (aV r) = (2 * r + 5)%nat /\ aW r = [pA] ++ pD :: aV r.
Proof.
  split; [|split; [|reflexivity]].
  - apply gdb_cons; [tauto|]. unfold aV. pose proof (gdb_rpBD (S r) [] eq_refl) as G. rewrite app_nil_r in G.
    cbn [app rp]. cbn [gdb]. cbn [rp] in G. cbn [gdb] in G. rewrite G. reflexivity.
  - unfold aV. rewrite length_app, rp_len. cbn [length]. lia.
Qed.
Definition yW (r : nat) : list ps := [pC; pC; pA] ++ rp pC pD (S r) ++ [pB].
Definition yV (r : nat) : list ps := [pA] ++ rp pC pD (S r) ++ [pB].
Lemma yW_len r : length (yW r) = (2 * r + 6)%nat.
Proof. unfold yW. rewrite !length_app, rp_len. cbn [length]. lia. Qed.
Lemma yW_Tv r : 15 * Tv (yW r) = 89344 * 16 ^ N.of_nat r + 56.
Proof.
  unfold yW. pose proof (Tv_CD (S r)) as A0. rewrite Tv_app, (Tv_app (rp pC pD (S r))). rewrite length_app, rp_len. cbn [length].
  replace (2 * S r + 1)%nat with (S (2 * S r)) by lia. rewrite p4_odd.
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in *.
  change (Tv [pC; pC; pA]) with 92. change (Tv [pB]) with 8. change (4 ^ N.of_nat 1) with 4. lia.
Qed.
Lemma yV_ok r : gdb (pC :: yV r) = true /\ length (yV r) = (2 * r + 4)%nat /\ yW r = [pC] ++ pC :: yV r.
Proof.
  split; [|split; [|reflexivity]].
  - apply gdb_cons; [tauto|]. unfold yV. cbn [app rp]. cbn [gdb]. rewrite (gdb_rpCD r [pB]) by reflexivity. reflexivity.
  - unfold yV. rewrite !length_app, rp_len. cbn [length]. lia.
Qed.
Local Open Scope Z_scope.
Definition st1E (p : nat) (c : cst) (k : nat) (gA0 gB0 : Z) : Z :=
  lin3s2_train.stepZ (UoN (S (S p))) (lin3d39_inst.cAN (S (S p))) (lin3s2_train.pw2 (S (S p)))
    (cstepN (S p) (eE p c k gA0 gB0) (6 * lin3e0_fastphi.LpF p)) (6 * lin3e0_fastphi.LpF (p - 1)).
Definition G1E (p : nat) (c : cst) (k : nat) (gA0 gB0 : Z) : N := G1F p (st1E p c k gA0 gB0).
Definition WR (m0 : nat) : EvWin := mkWin (m0 + 5) (m0 + 5) (m0 + 6) (m0 + 5) (m0 + 5) (m0 + 6) (m0 + 5).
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
  assert (EM : (T0 mod 4 =? 0) = true).
  { apply Z.eqb_eq. rewrite ET. pose proof (LN_S (p - 2)) as LS. replace (S (p - 2)) with (p - 1)%nat in LS by lia.
    replace (90 * Lm - 16 * z - 2208 * a - 610) with ((90 * LN_ (p - 2) - 4 * z - 552 * a - 130) * 4) by lia.
    apply Z_mod_mult. }
  split; [exact ET|]. split; [exact EM|]. unfold tailF. cbv zeta. rewrite EM. reflexivity.
Qed.
Lemma T15 : 15 * T0 = 3720 * u + 356352 * Fk + 3840 * a + 1248.
Proof. destruct tail1 as (ET & _). destruct atoms as (_ & _ & A3 & _ & _ & A6 & _). rewrite ET. lia. Qed.
Lemma offE1 T G g : T = 90 * Lm - 16 * z - 2208 * a - 610 -> Z.of_N G = 16 * z + 102 * Lm + 2070 * a + 622 -> (4100 <= g)%N ->
  offB (p - 1) M2 (m0 + 5) (m0 + 6) T G g = true.
Proof.
  intros ET EG Hg. destruct (ev_rt m0 l Hm He HN HL) as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1).
  destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1]. pose proof (lvE_La m0 l Hm He HN HL) as La.
  destruct (z15 m0 l Hm He HN HL) as (Z15 & _).
  destruct (aV_ok r) as (GV & LV & EW).
  refine (off_word m0 l Hm He HN HL r M2 T G g _ _ _ Em ltac:(clear;lia) GV LV EW ltac:(discriminate) _ _ _ Hg).
  - pose proof (aW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : 4 ^ Z.of_nat (S (2 * r + 7)) = 65536 * 16 ^ Z.of_nat r).
    { replace (Z.of_nat (S (2 * r + 7))) with (2 * Z.of_nat r + 8) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by (clear - A4 Ek Em HT Hm Hr Kp Pa;lia). change (4 ^ 2) with 16. change (4 ^ 8) with 65536. ring. }
    replace (15 * (T - Z.of_N (Tv (aW r)))) with (22272 * E + 930 * 4 ^ Z.of_nat p + (-12) * 4 ^ Z.of_nat (S (2 * r + 7))).
    2: { rewrite EP, F4, ET. set (X := 16 ^ Z.of_nat r) in *. set (TV := Z.of_N (Tv (aW r))) in *. set (EE := E) in *. set (zz := z) in *.
         clearbody X TV EE zz. clear - A4 Ek Em HT Hm Kp Pa Z15;lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|]; apply Z.divide_mul_r.
    + rewrite p16_4. apply p4_dvd. lia.
    + apply p4_dvd. lia.
    + apply Z.divide_refl.
  - replace (Z.of_nat M2) with (Z.of_nat p + 2) by (clear; lia).
    replace (Z.of_nat (S M2)) with (Z.of_nat p + 3) by (clear; lia).
    rewrite !Z.pow_add_r, F4 by (clear; lia).
    change (4 ^ 2) with 16. change (4 ^ 3) with 64. lia.
  - clear - EG HL1 La Pa A21 Z0 Z1. lia.
Qed.
Theorem offAll1 j1 g : (4100 <= g)%N -> offAllB M2 (p - 1) (m0 + 5) j1 (m0 + 6) G1 g = true.
Proof.
  intro Hg. destruct tail1 as (ET & EM & ETl). destruct st1_val as [_ EG].
  pose proof (lvE_p3 m0 l Hm He HN HL) as Hp.
  unfold offAllB. cbv zeta. rewrite EM, ETl. cbn [tq tM tT tG]. rewrite (offE1 _ _ g ET EG Hg).
  replace (Nat.leb 2 (p - 1)) with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
Qed.
Lemma EV1_eq : EV1 = EvEo (p - 1) M2 0 T0.
Proof. destruct tail1 as (_ & _ & ETl). unfold EvEF. cbv zeta. rewrite ETl. reflexivity. Qed.
Lemma EV2_eq : EV2 = EvEo (p - 1) (S M2) 0 (- 256 * z - 870 * Lm - 36288 * a - 10842).
Proof. destruct (tailE m0 l Hm He HN HL) as (_ & _ & Eq & EMt & ETt & _). unfold EvEF. cbv zeta. rewrite Eq, EMt, ETt. reflexivity. Qed.
Lemma pw_2p1 : 4 ^ Z.of_nat (M2 + (p - 1) - 2) = 4 * (u * u) /\ 4 ^ Z.of_nat (S M2 + (p - 1) - 2) = 16 * (u * u) /\ 16 ^ Z.of_nat (p - 1) = u * u.
Proof.
  pose proof (lvE_p3 m0 l Hm He HN HL) as Hp. split; [|split].
  - replace (Z.of_nat (M2 + (p - 1) - 2)) with (Z.of_nat (p - 1) + Z.of_nat (p - 1) + 1) by lia. rewrite !Z.pow_add_r by lia. ring.
  - replace (Z.of_nat (S M2 + (p - 1) - 2)) with (Z.of_nat (p - 1) + Z.of_nat (p - 1) + 2) by lia. rewrite !Z.pow_add_r by lia. ring.
  - apply pow4_sq.
Qed.
Theorem EV1_15 : 15 * EV1 = 4096 * (u * u) - 11403264 * (u * Fk) - 122880 * (u * a) - 39936 * u - 76.
Proof.
  pose proof T15 as HT. destruct pw_2p1 as (P1 & _ & P3). rewrite EV1_eq. pose proof (EvEo15 (p - 1) M2 0 T0) as EQ.
  rewrite P1, P3 in EQ.
  assert (HuT : 15 * (u * T0) = 3720 * (u * u) + 356352 * (u * Fk) + 3840 * (u * a) + 1248 * u).
  { replace (15 * (u * T0)) with (u * (15 * T0)) by ring. rewrite HT. ring. }
  set (ev := EvEo (p - 1) M2 0 T0) in *. set (uT := u * T0) in *.
  replace (480 * u * T0) with (480 * uT) in EQ by (unfold uT; ring).
  set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (u1 := u) in *.
  clearbody ev uT uu uf ua u1. clear - EQ HuT;lia.
Qed.
Theorem EV2_15 : 15 * EV2 = 65536 * (u * u) - 182452224 * (u * Fk) - 1505280 * (u * a) - 489216 * u - 76.
Proof.
  destruct pw_2p1 as (_ & P2 & P3). destruct atoms as (_ & _ & A3 & _ & _ & A6 & _). rewrite EV2_eq.
  set (TT := - 256 * z - 870 * Lm - 36288 * a - 10842).
  pose proof (EvEo15 (p - 1) (S M2) 0 TT) as EQ. rewrite P2, P3 in EQ.
  assert (HT : 15 * TT = 5701632 * Fk + 13320 * u + 47040 * a + 15288) by (unfold TT; (clear - A3 A6; lia)).
  assert (HuT : 15 * (u * TT) = 5701632 * (u * Fk) + 13320 * (u * u) + 47040 * (u * a) + 15288 * u).
  { replace (15 * (u * TT)) with (u * (15 * TT)) by ring. rewrite HT. ring. }
  set (ev := EvEo (p - 1) (S M2) 0 TT) in *. set (uT := u * TT) in *.
  replace (480 * u * TT) with (480 * uT) in EQ by (unfold uT; ring).
  set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (u1 := u) in *.
  clearbody ev uT uu uf ua u1. (clear - EQ HuT; lia).
Qed.
Lemma EV_bds : 3000 * (u * u) <= 15 * EV1 /\ 15 * EV1 <= 4096 * (u * u) /\ 50000 * (u * u) <= 15 * EV2 /\ 15 * EV2 <= 65536 * (u * u).
Proof.
  pose proof EV1_15 as E1. pose proof EV2_15 as E2. destruct bnds as (B1 & B2 & B3 & B4 & B5 & B6 & _).
  set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (u1 := u) in *.
  set (e1 := EV1) in *. set (e2 := EV2) in *. clearbody uu uf ua u1 e1 e2. repeat split; lia.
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
  YF M2 p G2 g = EV2 - EV1 + 48 * z + 312 * Lm + 6944 * a + 2128 /\
  15 * YF M2 p G2 g = 61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u - 1069056 * Fk - 6720 * a - 2184.
Proof.
  intro Eg. pose proof EV1_15 as E1. pose proof EV2_15 as E2. destruct atoms as (_ & _ & A3 & _ & _ & A6 & _).
  assert (EY : YF M2 p G2 g = EV2 - EV1 + 48 * z + 312 * Lm + 6944 * a + 2128) by (unfold YF; lia).
  split; [exact EY|]. rewrite EY.
  set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (u1 := u) in *.
  set (e1 := EV1) in *. set (e2 := EV2) in *. clearbody uu uf ua u1 e1 e2. lia.
Qed.
Theorem passE g : Z.of_N g = EV1 - 48 * z - 312 * Lm - 6944 * a - 2124 -> passB M2 p (m0 + 5) G2 g = true.
Proof.
  intro Eg. destruct (Y_val g Eg) as [_ Y15]. destruct (ev_rt m0 l Hm He HN HL) as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct factsR as (Pa & A21 & La & HL1 & Z0 & Z1 & A3 & V1 & _). destruct bnds as (B1 & B2 & B3 & B4 & B5 & B6 & _ & B8 & B9).
  destruct (win_size m0 l Hm He HN HL) as [WS WP]. destruct atoms as (_ & _ & _ & _ & _ & _ & A7 & _).
  destruct (yV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  assert (WS2 : (4 * N.of_nat (M2 + p + 3) + 7 <= 4 ^ N.of_nat (m0 + 5))%N).
  { apply N2Z.inj_le. rewrite N2Z.inj_add, N2Z.inj_mul, p4_NZ, nat_N_Z.
    replace (Z.of_nat (m0 + 5)) with (Z.of_nat (S m0) + 4) by (clear; lia).
    rewrite Z.pow_add_r, <- (lev_a4 m0 l ltac:(clear - Hm; lia) HN HL) by (clear; lia). change (4 ^ 4) with 256. cbn [Z.of_N]. clear - Pa A21. lia. }
  set (Y := YF M2 p G2 g) in *.
  assert (HY0 : 0 <= Y).
  { set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (u1 := u) in *. set (ff := Fk) in *. clearbody uu uf ua u1 ff Y. lia. }
  assert (HY1 : Y < 4 ^ Z.of_nat (S (M2 + p + 3))).
  { replace (Z.of_nat (S (M2 + p + 3))) with (Z.of_nat (p - 1) + Z.of_nat (p - 1) + 8) by (clear - A21 A7 B6 Hm Pa;lia). rewrite !Z.pow_add_r by (first [clear - A21 A7 B6 Hm Pa; lia | clear; lia | lia]). change (4 ^ 8) with 65536.
    replace (u * u * 65536) with (65536 * (u * u)) by ring.
    set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (u1 := u) in *. set (ff := Fk) in *. clearbody uu uf ua u1 ff Y. lia. }
  assert (HC : (Z.to_N Y mod 4 ^ N.of_nat (S (2 * r + 6)))%N = Tv (yW r)).
  { apply cong_mod; [exact HY0 | apply yW_len |].
    pose proof (yW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : 4 ^ Z.of_nat (S (2 * r + 6)) = 16384 * 16 ^ Z.of_nat r).
    { replace (Z.of_nat (S (2 * r + 6))) with (2 * Z.of_nat r + 7) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by (first [clear - A21 A4 A7 B6 Ek Em HT Hm Hr Kp Pa WP Y Y15; lia | clear; lia | clear - Hr; lia | lia]). change (4 ^ 2) with 16. change (4 ^ 7) with 16384. ring. }
    replace (15 * (Y - Z.of_N (Tv (yW r)))) with
      (u * (61440 * u - 171048960 * Fk - 1382400 * a - 448800) + (- 1069056) * Fk + (-6) * 4 ^ Z.of_nat (S (2 * r + 6))).
    2: { rewrite EP. replace (u * (61440 * u - 171048960 * Fk - 1382400 * a - 448800))
           with (61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u) by ring.
         set (X := 16 ^ Z.of_nat r) in *. set (TV := Z.of_N (Tv (yW r))) in *.
         set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (u1 := u) in *. set (ff := Fk) in *.
         clearbody X TV uu uf ua u1 ff Y. clear - A4 Ek Em HT Hm Kp Pa Y15;lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|].
    - apply Z.divide_mul_l. apply p4_dvd. (clear - A21 A4 A7 B6 Ek Em HT Hm Kp Pa WP Y Y15; lia).
    - apply Z.divide_mul_r. rewrite p16_4. apply p4_dvd. (clear - A21 A4 A7 B6 Ek Em HT Hm Hr Kp Pa WP Y Y15; lia).
    - apply Z.divide_mul_r. apply Z.divide_refl. }
  assert (Hx4 : (Z.to_N Y mod 4)%N = 0%N).
  { pose proof (mod_pow_le (Z.to_N Y) 1 (S (2 * r + 6)) ltac:(clear; lia)) as H4. rewrite HC in H4. change (4 ^ N.of_nat 1)%N with 4%N in H4.
    rewrite <- H4. apply Tv_mod4. }
  assert (Hn2 : (S (length (yV r)) <= 2 * r + 6)%nat) by (rewrite LV; clear; lia).
  rewrite EW in HC.
  destruct (win_mod _ _ _ _ _ HC Hn2 NV ltac:(discriminate)) as [WL WD]. rewrite LV in WL, WD.
  assert (E5 : (m0 + 5)%nat = S (2 * r + 4)) by (clear - Em; lia).
  rewrite E5. unfold passB. cbv zeta. fold Y. apply and9.
  - apply Z.leb_le. exact HY0.
  - apply N.eqb_eq. exact Hx4.
  - apply toN_lt; assumption.
  - reflexivity.
  - apply Nat.leb_le. clear - Em WP. lia.
  - exact WD.
  - rewrite WL. exact OB.
  - apply N.leb_le. rewrite <- E5. exact WS2.
  - apply N.leb_le. clear - Eg La Pa A21 Z0 Z1 V1 HL1. lia.
Qed.
Local Notation kk := (Nat.pred (kOf l)).
Local Notation EVk := (EvEK (lp l) (xqN (m0 + 2) (Nat.pred (kOf l)))).
Definition FbReal (Fb : N) : Prop :=
  Z.of_N Fb = EVk - 24 * LN_ p - 12 * zA p c gA gB kk - 1976 * a - 588.
Lemma Hm1 : (1 <= m0)%nat. Proof. lia. Qed.
Lemma kk_F : 16 ^ Z.of_nat kk = Fk.
Proof. rewrite <- Nat.sub_1_r. reflexivity. Qed.
Theorem EVk_15 : 15 * EVk = 61696 * (u * u) - 712704 * (u * Fk) - 122880 * (u * a) - 39936 * u - 76.
Proof.
  pose proof (EV15 m0 l Hm1 HN HL kk) as E0. pose proof (xz15 m0 l Hm1 HN HL kk) as X. cbv beta in E0.
  destruct atoms as (A1 & A2 & _). destruct bnds as (_ & _ & _ & _ & _ & _ & B7 & _).
  rewrite kk_F in X. rewrite A1, A2 in E0.
  set (xk := xZ p c (KfL p) gA gB kk) in *.
  assert (HX : 15 * (u * xk) = 13248 * (u * Fk) + 23040 * (u * (a * Fk)) + 960 * (u * a) + 312 * u).
  { replace (15 * (u * xk)) with (u * (15 * xk)) by ring. rewrite X. ring. }
  replace (4 * u * xk) with (4 * (u * xk)) in E0 by ring.
  set (ux := u * xk) in *. set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (uaf := u * (a * Fk)) in *.
  set (u1 := u) in *. set (ev := EVk) in *. clearbody ux uu uf ua uaf u1 ev. lia.
Qed.
Lemma P0K_lv : P0K (m0 + 2) = (2 * p + 3)%nat.
Proof.
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa _]. unfold P0K, lK. replace (m0 + 2 - 1)%nat with (S m0) by lia.
  rewrite LpN_S. pose proof (LpN_eq m0) as EL. unfold aL in Pa. lia.
Qed.
Lemma deb3 : debB (2 * p + 3) = true /\ ccF p = 4%nat.
Proof.
  split; [apply debB_all; lia|]. unfold ccF. rewrite <- P0K_lv. apply debc_K. lia.
Qed.
Theorem g1_val Fb : gF M2 (p - 1) G1 Fb = Z.of_N Fb - EV1 - 6 * Z.of_nat p - 20.
Proof.
  pose proof (gbc m0 l Hm1 HN HL) as GB. unfold KfL in GB. cbn [gBv cOvv] in GB.
  pose proof (lvE_p3 m0 l Hm He HN HL) as Hp.
  unfold gF, lifeF. replace (M2 + (p - 1) + 3)%nat with (2 * p + 4)%nat by lia. lia.
Qed.
Theorem g1_15 Fb : FbReal Fb ->
  15 * gF M2 (p - 1) G1 Fb = 57600 * (u * u) + 10690560 * (u * Fk) - 1830 * u + 16704 * Fk - 6060 * a - 1944.
Proof.
  intro HF. unfold FbReal in HF. rewrite (g1_val Fb), HF. pose proof EVk_15 as E0. pose proof EV1_15 as E1.
  destruct (z_closed m0 l Hm1 HN HL kk) as [ZK _]. rewrite kk_F in ZK.
  destruct atoms as (_ & _ & A3 & _ & A5 & _ & _ & _ & Pa & _). destruct (lvE_L m0 l Hm He HN HL) as (L0 & _).
  rewrite L0. replace (- (3312 + 5760 * a) * Fk) with (- 3312 * Fk - 5760 * (a * Fk)) in ZK by ring.
  set (zk := zA p c gA gB kk) in *. set (af := a * Fk) in *.
  set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (u1 := u) in *. set (ff := Fk) in *.
  set (ev := EVk) in *. set (e1 := EV1) in *. clearbody zk af uu uf ua u1 ff ev e1. lia.
Qed.
Lemma g1_lb Fb : FbReal Fb -> 1000 * u <= gF M2 (p - 1) G1 Fb.
Proof.
  intro HF. pose proof (g1_15 Fb HF) as G. destruct bnds as (_ & _ & B3 & B4 & _ & B6 & _ & B8 & B9). destruct atoms as (_ & _ & _ & _ & _ & _ & A7 & A8 & _).
  set (uu := u * u) in *. set (uf := u * Fk) in *. set (u1 := u) in *. set (ff := Fk) in *. set (g := gF M2 (p - 1) G1 Fb) in *.
  clearbody uu uf u1 ff g. lia.
Qed.
Theorem evenE Fb : lNA l <= WB p -> FbReal Fb ->
  evenChk p c k gA gB Fb (lNA l) 0 (WR m0) =
  Some (mkOut (eE p c k gA gB) st1 (aF M2 (p - 1) G1) (gF M2 (p - 1) G1 Fb) (e2E p c k gA gB) (st3E p c k gA gB h1) (st2E p c k gA gB)).
Proof.
  intros HNA HF. destruct factsR as (Pa & A21 & La & HL1 & Z0 & Z1 & A3 & V1 & V2).
  destruct (numE m0 l Hm He HN HL) as (M1 & M2e & M3 & M4 & M5 & M6 & EG & KD).
  destruct (cstE m0 l Hm He HN HL) as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0' & W0 & W3 & KT & KDm & C1 & MR).
  destruct (levC m0 l ltac:(lia) HN HL) as (EUA & EUB & ECA & ECB & _ & _ & _ & EWA & EWB).
  destruct (lvE_L m0 l Hm He HN HL) as (L0 & _).
  destruct (z_closed m0 l ltac:(lia) HN HL 1%nat) as [ZA1 _]. destruct (z_closed m0 l ltac:(lia) HN HL 0%nat) as [ZA0 ZB0].
  change (16 ^ Z.of_nat 1) with 16 in ZA1. change (16 ^ Z.of_nat 0) with 1 in ZA0.
  destruct h1_ok as (H0 & EFb & H41). pose proof a1_val as EA. pose proof (g1_lb Fb HF) as GL. destruct bnds as (_ & _ & _ & _ & _ & B6 & _).
  destruct deb3 as [DB CC]. pose proof HN as (Hp & HgA & HgB & HC).
  assert (HFb41 : (4100 <= Fb)%N).
  { pose proof (g1_val Fb) as GV. set (g := gF M2 (p - 1) G1 Fb) in *. set (u1 := u) in *. set (e1 := EV1) in *. clearbody g u1 e1. lia. }
  unfold WR. apply evenChk_intro; cbn [k0a j1a jwa k0b j1b jwb jpp].
  - apply and6.
    + apply Nat.leb_le. clear - A21 A3 B6 EA EG La Pa V1 ZA0;lia.
    + apply Nat.leb_le. exact (kOf_ge2 m0 l ltac:(lia) HN HL).
    + apply Z.leb_le. exact HgA.
    + apply Z.leb_le. exact HgB.
    + exact HC.
    + apply lin3e63_step.kStop_affL.
  - exact reent1.
  - apply and6.
    + exact (offAll1 _ Fb HFb41).
    + unfold ovfB. apply Z.leb_le. change (lifeF M2 (p - 1) (G1F p st1) + Z.of_nat (lin3m3_ovf.cOvN (M2 + (p - 1) + 3)) + 4 <= Z.of_N Fb).
      assert (GD : gF M2 (p - 1) G1 Fb = Z.of_N Fb - 4 - lifeF M2 (p - 1) G1 - Z.of_nat (lin3m3_ovf.cOvN (M2 + (p - 1) + 3))) by reflexivity.
      change (G1F p st1) with G1.
      set (g := gF M2 (p - 1) G1 Fb) in *. set (u1 := u) in *. set (lf := lifeF M2 (p - 1) G1) in *.
      set (co := Z.of_nat (lin3m3_ovf.cOvN (M2 + (p - 1) + 3))) in *. clearbody g u1 lf co. lia.
    + apply Z.leb_le. change (5 <= aF M2 (p - 1) G1). rewrite EA. clear - A3 B6 EA EG La Pa V1 ZA1;lia.
    + apply Z.leb_le. change (0 <= mRE p c k gA gB). rewrite M1. clear - A21 A3 B6 EA EG La Pa V1 Z1 ZA1;lia.
    + apply Z.leb_le. rewrite EWA, ECA, L0. clear - A21 A3 B6 EA EG Pa V1 ZA0 ZA1;lia.
    + apply Z.leb_le. rewrite M2e, EUB, L0. clear - A21 A3 B6 EA EG La Pa V1 Z1 ZA1;lia.
  - destruct (bevB_ok p c k gA gB h1 (bevE m0 l Hm He HN HL h1 H0)) as [BE _]. exact BE.
  - apply andb_true_intro. split.
    + apply Z.leb_le. unfold mmemZ. rewrite M3, W0, C0. clear - A3 B6 EA EG La Pa V1 Z0 ZA1;lia.
    + apply Z.leb_le. rewrite ECB, ZB0, L0. rewrite EWB, L0 in HNA. clear - A3 B6 EA EG EWB HNA L0 La Pa V1 ZA0;lia.
  - pose proof (reentE m0 l Hm He HN HL) as RE. apply isS_some in RE. destruct RE as [[e' st2'] R2].
    destruct (reentE_val _ _ _ _ _ _ _ R2) as [-> ->]. exact R2.
  - apply and4.
    + rewrite <- FbT_eq. exact (offAllE m0 l Hm He HN HL _ H41).
    + rewrite <- FbT_eq. exact (passE _ EFb).
    + exact DB.
    + apply Z.leb_le. rewrite CC. change (Z.of_nat 4) with 4.
      change (4 <= gF M2 (p - 1) G1 Fb). set (g := gF M2 (p - 1) G1 Fb) in *. set (u1 := u) in *. clearbody g u1. lia.
Qed.
End RealE.
#[local] Unset Default Proof Using.
End lin3e76_num.
