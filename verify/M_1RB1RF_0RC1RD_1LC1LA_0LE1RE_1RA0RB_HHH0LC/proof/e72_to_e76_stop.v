(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import c3_to_d28_climb d20_to_d39_inst d26_to_e65_const d40_to_r20_jumpc d42_to_e55_reent e16_to_e16_chk e22_to_e55_even e25_to_e74_c0
 e29_to_e55_aoff e29_to_e67_alg e36_to_e78_old e55_to_e63_step e56_to_e57_ev e67_to_e72_word e68_to_e71_cert e72_climb_to_climb.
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

Module lin3e72_ind.
Import lin3d16_seeds lin3e23_seq lin3e56_memo lin3e56_k3 lin3e67_step lin3e70_step lin3e70_real lin3e71_step lin3e72_run.
Definition LCIE_prem : Prop := forall m l, S (lp l) = pk (S m) -> cstOK (lp l) (lc l) = true -> LCIE l = true.
Theorem stepE_one m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> LCIE l = true -> RealL (S m0) (nextE (S m0) l).
Proof.
  intros Hm He HR HI. pose proof HR as (HS & HN & HL & HNA).
  exact (stepE_realR m0 (WE m0) l HR (runE_all m0 l Hm He HN HL HNA) HI).
Qed.
Theorem stepE_all : LCIE_prem -> forall m0 l, (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> RealL (S m0) (nextE (S m0) l).
Proof.
  intros HP m0 l Hm He HR. pose proof HR as (HS & HN & HL & HNA).
  apply (stepE_one m0 l Hm He HR). destruct HN as (_ & _ & _ & HC). destruct HL as (Ep & _). exact (HP m0 l Ep HC).
Qed.
Fixpoint seqL (n : nat) : Lv :=
  match n with
  | O => lv3
  | S n' => if Nat.even n' then nextO (S (S n')) (seqL n') else nextE (S (S n')) (seqL n')
  end.
Theorem memo_seq : LCIE_prem -> forall n, RealL (S n) (seqL n).
Proof.
  intros HP n. induction n as [|n IH]; [exact real3|].
  cbn [seqL]. destruct (Nat.even n) eqn:Ev.
  - apply stepO_inv; [lia | rewrite Nat.odd_succ; exact Ev | exact IH].
  - assert (Hn : (1 <= n)%nat) by (destruct n; [discriminate | lia]).
    apply (stepE_all HP); [lia | | exact IH]. rewrite Nat.even_succ. unfold Nat.odd. rewrite Ev. reflexivity.
Qed.
End lin3e72_ind.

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
Lemma aW_len r : length (aW r) = (2 * r + 7)%nat.
Proof. unfold aW. rewrite length_app, rp_len. cbn [length]. lia. Qed.
Lemma aW_Tv r : 15 * Tv (aW r) + 32 = 791552 * 16 ^ N.of_nat r.
Proof.
  unfold aW. pose proof (Tv_BD (S (S r))) as A0. rewrite Tv_app, rp_len, p4_2.
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in *. set (X := 16 ^ N.of_nat r) in *.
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
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in *. set (X := 16 ^ N.of_nat r) in *.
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
  { change 65536 with (16 ^ 4). apply Z.pow_le_mono_r; (first [clear - A21 A4 EE Ek Em Hp Ht Kp Pa Z15 ZP; lia | clear; lia | lia]). }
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
  assert (H1 : 16384 * ff <= uu) by lia. assert (H2 : 50000000 * aa <= uu) by lia. assert (H3 : 1000000000 <= uu) by lia.
  assert (M1 : 0 <= uu * (uu - 16384 * ff)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M2 : 0 <= uu * (uu - 50000000 * aa)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M3 : 0 <= uu * (uu - 1000000000)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M4 : 0 <= uu * ff) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M5 : 0 <= uu * aa) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M6 : uu * uu = uu * (768 * (aa * ff) + 256 * ff)) by (rewrite <- A5; reflexivity).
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
  pose proof (lvE_La m0 l Hm He HN HL) as La. pose proof (lvE_p3 m0 l Hm He HN HL) as Hp.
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
  destruct (z15 m0 l Hm He HN HL) as (Z15 & _). destruct (win_size m0 l Hm He HN HL) as [WS WP].
  destruct (aV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  assert (HT0 : 0 <= T) by lia.
  assert (HC : (Z.to_N T mod 4 ^ N.of_nat (S (2 * r + 7)))%N = Tv (aW r)).
  { apply cong_mod; [lia | apply aW_len |].
    pose proof (aW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : 4 ^ Z.of_nat (S (2 * r + 7)) = 65536 * 16 ^ Z.of_nat r).
    { replace (Z.of_nat (S (2 * r + 7))) with (2 * Z.of_nat r + 8) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by (clear - A4 Ek Em HT Hm Hr Kp Pa;lia). change (4 ^ 2) with 16. change (4 ^ 8) with 65536. ring. }
    replace (15 * (T - Z.of_N (Tv (aW r)))) with (22272 * E + 930 * 4 ^ Z.of_nat p + (-12) * 4 ^ Z.of_nat (S (2 * r + 7))).
    2: { rewrite EP, F4, ET. set (X := 16 ^ Z.of_nat r) in *. set (TV := Z.of_N (Tv (aW r))) in *. set (EE := E) in *. set (zz := z) in *.
         clearbody X TV EE zz. clear - A4 Ek Em HT Hm Kp Pa Z15;lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|]; apply Z.divide_mul_r.
    - rewrite p16_4. apply p4_dvd. lia.
    - apply p4_dvd. lia.
    - apply Z.divide_refl. }
  assert (H2 : (2 * 4 ^ N.of_nat p <= Z.to_N T)%N).
  { apply N2Z.inj_le. rewrite N2Z.inj_mul, p4_NZ, Z2N.id, F4 by lia. cbn [Z.of_N]. (clear - A21 A4 ET Ek Em Hm Kp La Pa Z0 Z1 Z15; lia). }
  assert (Hn1 : (S (2 * r + 7) <= p)%nat) by (clear - Em Kp Ek Ht; lia).
  assert (Hn2 : (S (length (aV r)) <= 2 * r + 7)%nat) by (rewrite LV; clear; lia).
  assert (E6 : (m0 + 6)%nat = S (2 * r + 5)) by (clear - Em; lia).
  assert (B3 : Nat.leb 2 (m0 + 5) = true) by (apply Nat.leb_le; clear; lia).
  assert (B4 : Nat.leb (m0 + 5) (S (2 * r + 5)) = true) by (apply Nat.leb_le; clear - Em; lia).
  assert (B5 : Nat.leb (2 * (m0 + 5) + S (2 * r + 5)) (p - 1) = true) by (apply Nat.leb_le; clear - Em WP; lia).
  assert (B6 : Nat.leb (S (2 * r + 5)) M2 = true) by (apply Nat.leb_le; clear - Em WP; lia).
  assert (B7 : (4 * N.of_nat (M2 + (p - 1)) + 7 <=? 4 ^ N.of_nat (m0 + 5))%N = true).
  { apply N.leb_le. replace (M2 + (p - 1))%nat with (2 * p + 1)%nat by (clear - WP; lia). clear - WS. lia. }
  assert (B11 : (4 ^ N.of_nat M2 + 4 ^ N.of_nat (p - 1) <=? Z.to_N T)%N = true).
  { apply N.leb_le. apply N2Z.inj_le. rewrite N2Z.inj_add, !p4_NZ, Z2N.id by exact HT0.
    replace (Z.of_nat M2) with (Z.of_nat p + 2) by (clear; lia). rewrite Z.pow_add_r, F4 by (clear; lia). change (4 ^ 2) with 16.
    assert (4 ^ Z.of_nat (p - 1) <= 4 ^ Z.of_nat p) by (apply Z.pow_le_mono_r; clear - WP; lia). clear HC H2. lia. }
  assert (B12 : (Z.to_N T <? 4 ^ N.of_nat (S M2))%N = true).
  { apply toN_lt; [exact HT0|]. replace (Z.of_nat (S M2)) with (Z.of_nat p + 3) by (clear; lia). rewrite Z.pow_add_r, F4 by (clear; lia).
    change (4 ^ 3) with 64. clear HC H2. lia. }
  assert (B13 : (6 <=? G)%N = true) by (apply N.leb_le; clear - EG HL1 La Pa A21 Z0 Z1; lia).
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
  assert (EH : Z.of_N h1 = EV1 + 16 * z + 104 * Lm + 2208 * a + 680) by lia.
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

Module lin3e76_gap.
Import lin3b1_jump lin3s7_blk lin3e22_chk lin3e23_seq lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq lin3e35_kap lin3e55_off lin3e56_memo
 lin3e63_step lin3e67_step lin3e67_lock lin3e74_cyc lin3e72_word lin3e72_climb lin3e69_stop lin3e76_num lin3e36_ar lin3e36_res lin3e36_resK
 lin3e29_chain.
Lemma Ai5 j : 5 * Z.of_N (Ai j) + 1 = 16 ^ Z.of_nat j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [Ai]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. Qed.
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
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Local Notation zAi := (zA (lp l) (lc l) (lgA l) (lgB l)).
Local Notation EV := (fun i : nat => EvEK (lp l) (xqN (m0 + 2) i)).
Lemma P0K_real : P0K (m0 + 2) = (2 * p + 3)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. unfold P0K, lK. replace (m0 + 2 - 1)%nat with (S m0) by lia.
  rewrite LpN_S. pose proof (LpN_eq m0) as EL. unfold aL in Pa. lia.
Qed.
Lemma lK_real : Z.of_N (lK (m0 + 2)) = 4 * a + 1.
Proof. unfold lK. replace (m0 + 2 - 1)%nat with (S m0) by lia. rewrite LpN_S. pose proof (LpN_eq m0) as EL. unfold aL. lia. Qed.
Lemma WK_real : Z.of_N (WK (m0 + 2)) = 16 * P4.
Proof.
  unfold PbK. rewrite P0K_real, N2Z.inj_pow, nat_N_Z. change (Z.of_N 2) with 2.
  replace (Z.of_nat (S (2 * p + 3))) with (4 + 2 * Z.of_nat p) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by lia. reflexivity.
Qed.
Theorem GK_val j : 5 * Z.of_N (GK (m0 + 2) j) =
  160 * (P4 * ((1440 * a + 828) * 16 ^ Z.of_nat j)) + (1440 * a + 828) * 16 ^ Z.of_nat j - 160 * P4 - 2020 * a - 668.
Proof.
  rewrite (GKZ (m0 + 2) ltac:(lia) j). unfold Gz, cz. rewrite lK_real, WK_real, p16_NZ, <- (Ai5 j). ring.
Qed.
Lemma gap_num i : (i < k)%nat ->
  EV i - 24 * L - 12 * zAi i - 1976 * a - 588 - EV (S i) - 6 * Z.of_nat p - 20 = 4 + Z.of_N (GK (m0 + 2) (S i)).
Proof.
  intro Hi. destruct (EV_bd m0 l Hm HN HL i Hi) as [_ ED]. destruct (z_closed m0 l Hm HN HL i) as [ZA _].
  pose proof (GK_val (S i)) as EG. pose proof (P4_L m0 l Hm HN HL) as PL. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  cbv beta in *. rewrite Nat2Z.inj_succ, Z.pow_succ_r in EG by lia.
  set (X := 16 ^ Z.of_nat i) in *. set (pp := P4) in *. set (ll := L) in *. set (aa := a) in *.
  replace (32 * pp * ((13248 + 23040 * aa) * X)) with (423936 * (pp * X) + 737280 * (pp * (aa * X))) in ED by ring.
  replace (160 * (pp * ((1440 * aa + 828) * (16 * X)))) with (2119680 * (pp * X) + 3686400 * (pp * (aa * X))) in EG by ring.
  replace ((1440 * aa + 828) * (16 * X)) with (23040 * (aa * X) + 13248 * X) in EG by ring.
  replace (- (3312 + 5760 * aa) * X) with (- 3312 * X - 5760 * (aa * X)) in ZA by ring.
  set (px := pp * X) in *. set (pax := pp * (aa * X)) in *. set (ax := aa * X) in *.
  set (e0 := EvEK p (xqN (m0 + 2) i)) in *. set (e1 := EvEK p (xqN (m0 + 2) (S i))) in *. set (zi := zAi i) in *.
  set (g := Z.of_N (GK (m0 + 2) (S i))) in *. clearbody X pp ll aa px pax ax e0 e1 zi g. lia.
Qed.
Theorem gap_law Fb0 i : (i < k)%nat ->
  gapZ p c K kap gA gB Fb0 (S i) = 4 + Z.of_N (GK (m0 + 2) (S i)).
Proof.
  intro Hi. pose proof (gap_num i Hi) as GN. destruct (good_S m0 l Hm HN HL i Hi) as [G1 G2]. cbv beta in *.
  pose proof (FbZ_val m0 l Hm HN HL i Hi) as EF. cbv beta in EF.
  unfold gapZ. cbn [FbQ Nat.add]. rewrite (gK_val m0 l Hm HN HL).
  set (fz := FbZ p c K kap gA gB i) in *. set (e0 := EvEK p (xqN (m0 + 2) i)) in *. set (e1 := EvEK p (xqN (m0 + 2) (S i))) in *.
  set (g := Z.of_N (GK (m0 + 2) (S i))) in *. clearbody fz e0 e1 g. lia.
Qed.
Corollary gap_nat Fb0 i : (i < k)%nat ->
  Z.to_nat (gapZ p c K kap gA gB Fb0 (S i)) = (4 + N.to_nat (GK (m0 + 2) (S i)))%nat.
Proof. intro Hi. rewrite (gap_law Fb0 i Hi). lia. Qed.
Theorem fits_odd : Nat.odd m0 = true ->
  fitsK (m0 + 2) (k - i0K (m0 + 2) - 1) /\ (4 <= i0K (m0 + 2) + 1)%nat /\ (i0K (m0 + 2) + (k - i0K (m0 + 2) - 1) + 1 = k)%nat.
Proof.
  intro Ho. destruct (kOf_par m0 l Hm HN HL) as [Po _]. specialize (Po Ho).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  apply Nat.odd_spec in Ho. destruct Ho as [r Er].
  assert (EI : i0K (m0 + 2) = (r + 3)%nat).
  { replace (m0 + 2)%nat with (kaP true r) by (unfold kaP; lia). apply (i0_P true r). }
  rewrite EI. unfold fitsK. rewrite EI. unfold PbK. rewrite P0K_real. repeat split; lia.
Qed.
End Real.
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
Local Notation M2 := (S (S (lp l))).
Local Notation u := (4 ^ Z.of_nat (lp l - 1)).
Local Notation Fk := (16 ^ Z.of_nat (kOf l - 1)).
Local Notation G1 := (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation EV1 := (EvEF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Theorem EV1_k : EV1 = EvEK p (xqN (m0 + 2) k).
Proof.
  pose proof (EV15 m0 l ltac:(lia) HN HL k) as E0. pose proof (xz15 m0 l ltac:(lia) HN HL k) as X. cbv beta in E0.
  pose proof (EV1_15 m0 l Hm He HN HL) as E1.
  destruct (atoms m0 l Hm He HN HL) as (A1 & A2 & _ & A4 & _). destruct (bnds m0 l Hm He HN HL) as (_ & _ & _ & _ & _ & _ & B7 & _).
  rewrite A4 in X. rewrite A1, A2 in E0.
  set (xk := xZ p c (KfL p) gA gB k) in *.
  assert (HX : 15 * (u * xk) = 211968 * (u * Fk) + 368640 * (u * (a * Fk)) + 960 * (u * a) + 312 * u).
  { replace (15 * (u * xk)) with (u * (15 * xk)) by ring. rewrite X. ring. }
  replace (4 * u * xk) with (4 * (u * xk)) in E0 by ring.
  set (ux := u * xk) in *. set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (uaf := u * (a * Fk)) in *.
  set (u1 := u) in *. set (ev := EvEK p (xqN (m0 + 2) k)) in *. set (e1 := EV1) in *. clearbody ux uu uf ua uaf u1 ev e1. lia.
Qed.
Theorem g1_law Fb : FbReal m0 l Fb -> gF M2 (p - 1) G1 Fb = 4 + Z.of_N (GK (m0 + 2) k).
Proof.
  intro HF. unfold FbReal in HF. rewrite (g1_val m0 l Hm He HN HL Fb), EV1_k, HF.
  pose proof (kOf_ge2 m0 l ltac:(lia) HN HL) as K2.
  pose proof (gap_num m0 l ltac:(lia) HN HL (Nat.pred k) ltac:(lia)) as GN. cbv beta in GN.
  replace (S (Nat.pred k)) with k in GN by lia. exact GN.
Qed.
Theorem fits_even :
  fitsK (m0 + 2) (k - i0K (m0 + 2)) /\ (4 <= i0K (m0 + 2))%nat /\ (i0K (m0 + 2) + (k - i0K (m0 + 2)) = k)%nat /\
  (4 * (i0K (m0 + 2) + (k - i0K (m0 + 2))) + 2 * (m0 + 2) + 8 = PbK (m0 + 2))%nat.
Proof.
  destruct (ev_rt m0 l Hm He HN HL) as (r & t & Em & Hr & Ek & Ht & Kp & _).
  assert (EI : i0K (m0 + 2) = (r + 3)%nat).
  { replace (m0 + 2)%nat with (kaP false (r - 1)) by (unfold kaP; lia). rewrite (i0_P false (r - 1)). lia. }
  rewrite EI. unfold fitsK. rewrite EI. unfold PbK. rewrite (P0K_real m0 l ltac:(lia) HN HL). repeat split; lia.
Qed.
End RealE.
#[local] Unset Default Proof Using.
End lin3e76_gap.

Module lin3e76_odd.
Import lin3k_phi lin3s7_blk lin3e22_chk lin3e23_seq lin3e65_const lin3e65_tp lin3e65_lock lin3e69_lci lin3e69_seq lin3e56_memo lin3e63_step
 lin3e67_step lin3e67_lock lin3e74_cyc lin3e72_word lin3e72_climb lin3e69_stop lin3e76_num lin3e29_chain lin3e29_first.
Local Open Scope Z_scope. Local Open Scope N_scope.
Definition oW (r : nat) : list ps := [pC; pB; pB] ++ rp pC pD (S r).
Definition oV (r : nat) : list ps := [pB] ++ rp pC pD (S r).
Lemma oW_len r : length (oW r) = (2 * r + 5)%nat.
Proof. unfold oW. rewrite length_app, rp_len. cbn [length]. lia. Qed.
Lemma oW_Tv r : 15 * Tv (oW r) + 16 = 25216 * 16 ^ N.of_nat r.
Proof.
  unfold oW. pose proof (Tv_CD (S r)) as A0. rewrite Tv_app, rp_len, p4_2.
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in *. set (X := 16 ^ N.of_nat r) in *.
  change (Tv [pC; pB; pB]) with 104. lia.
Qed.
Lemma oV_ok r : gdb (pB :: oV r) = true /\ length (oV r) = (2 * r + 3)%nat /\ oW r = [pC] ++ pB :: oV r.
Proof.
  split; [|split; [|reflexivity]].
  - unfold oV. cbn [app]. cbn [gdb]. pose proof (gdb_rpCD (S r) [] eq_refl) as G. rewrite app_nil_r in G. rewrite G. reflexivity.
  - unfold oV. rewrite length_app, rp_len. cbn [length]. lia.
Qed.
Local Open Scope Z_scope.
Lemma EvES15 p T : 15 * EvES p T = 65536 * 16 ^ Z.of_nat p - 1920 * 4 ^ Z.of_nat p * T - 76.
Proof.
  unfold EvES. destruct (p16m1 p) as [X E]. rewrite E. set (B := 4 ^ Z.of_nat p).
  replace (65536 * (15 * X + 1) - 1920 * B * T - 76) with ((65536 * X - 128 * B * T + 4364) * 15) by ring.
  rewrite Z.div_mul by lia. ring.
Qed.
Lemma and9' (b1 b2 b3 b4 b5 b6 b7 b8 b9 : bool) :
  b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true -> b7 = true -> b8 = true -> b9 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 = true.
Proof. intros. subst. reflexivity. Qed.
#[local] Set Default Proof Using "All".
Section RealO.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation P := (4 ^ Z.of_nat (lp l)).
Local Notation E := (16 ^ Z.of_nat (kOf l)).
Local Notation Gs := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Local Notation FbV := (EvEK (lp l) (xqN (m0 + 2) (Nat.pred (kOf l))) - 24 * LN_ (lp l)
                       - 12 * zA (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l)) - 1976 * aL m0 - 588).
Lemma atomsO : P = 48 * (a * E) + 16 * E /\ 1 <= E /\ 256 * E <= P /\ 5 <= a /\ a <= P /\ 0 <= a * E.
Proof.
  destruct (pw_k m0 l Hm HN HL) as [PK _]. specialize (PK Ho). pose proof (P4_L m0 l Hm HN HL) as PL.
  pose proof (lev_am m0 l Hm HN HL) as Am.
  assert (E1 : 1 <= E) by (apply (Z.pow_le_mono_r 16 0); lia).
  replace ((3 * a + 1) * E) with (3 * (a * E) + E) in PK by ring.
  assert (AE5 : 5 * E <= a * E) by (apply mul_ge5; lia).
  assert (AE1 : a <= a * E) by (apply mul_ge1; lia).
  set (ae := a * E) in *. set (e := E) in *. set (pp := P) in *. clearbody ae e pp. lia.
Qed.
Theorem Yo_val g : Z.of_N g = FbV ->
  15 * YsZ p K Gs g = 47040 * (P * P) - 167040 * (P * E) + 390 * P - 1044 * E + 1920 * a + 624.
Proof.
  intro Eg. pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  unfold YsZ. rewrite Z.mul_sub_distr_l, EvES15, (T_val m0 l Hm HN HL), Eg.
  pose proof (EV15 m0 l Hm HN HL (Nat.pred k)) as E0. pose proof (xz15 m0 l Hm HN HL (Nat.pred k)) as X. cbv beta in E0.
  destruct (z_closed m0 l Hm HN HL k) as [ZK _]. destruct (z_closed m0 l Hm HN HL (Nat.pred k)) as [ZP _].
  pose proof (P4_L m0 l Hm HN HL) as PL. destruct atomsO as (A1 & _).
  assert (EE : E = 16 * 16 ^ Z.of_nat (Nat.pred k)).
  { replace (Z.of_nat k) with (Z.succ (Z.of_nat (Nat.pred k))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (E16 : 16 ^ Z.of_nat p = P * P).
  { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
  rewrite E16. set (F := 16 ^ Z.of_nat (Nat.pred k)) in *.
  set (xk := xZ p c K gA gB (Nat.pred k)) in *. set (zk := zA p c gA gB k) in *. set (zp := zA p c gA gB (Nat.pred k)) in *.
  set (ev := EvEK p (xqN (m0 + 2) (Nat.pred k))) in *.
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * (a * E)) in ZK by ring.
  replace (- (3312 + 5760 * a) * F) with (- 3312 * F - 5760 * (a * F)) in ZP by ring.
  replace ((13248 + 23040 * a) * F) with (13248 * F + 23040 * (a * F)) in X by ring.
  assert (AF : a * E = 16 * (a * F)) by (rewrite EE; ring).
  assert (HX : 15 * (P * xk) = 13248 * (P * F) + 23040 * (P * (a * F)) + 960 * (P * a) + 312 * P).
  { replace (15 * (P * xk)) with (P * (15 * xk)) by ring. rewrite X. ring. }
  assert (HZ : 15 * (P * zk) = - 3312 * (P * E) - 5760 * (P * (a * E)) - 678 * P - 2310 * (P * a)).
  { replace (15 * (P * zk)) with (P * (15 * zk)) by ring. rewrite ZK. ring. }
  assert (HP1 : P * P = 48 * (P * (a * E)) + 16 * (P * E)).
  { replace (P * P) with (P * (48 * (a * E) + 16 * E)) by (rewrite <- A1; ring). ring. }
  assert (HA2 : P * (a * E) = 16 * (P * (a * F))) by (rewrite AF; ring).
  assert (HE2 : P * E = 16 * (P * F)) by (rewrite EE; ring).
  replace (1920 * P * (- zk - 138 * a - 42 + 2)) with (- 1920 * (P * zk) - 264960 * (P * a) - 76800 * P) by ring.
  set (pxk := P * xk) in *. set (pzk := P * zk) in *. set (pp := P * P) in *. set (pe := P * E) in *. set (pf := P * F) in *.
  set (pae := P * (a * E)) in *. set (paf := P * (a * F)) in *. set (pa := P * a) in *. set (ae := a * E) in *. set (af := a * F) in *.
  set (p1 := P) in *. set (e1 := E) in *. set (ll := L) in *. set (aa := a) in *.
  clearbody pxk pzk pp pe pf pae paf pa ae af p1 e1 ll aa F xk zk zp ev. clear - A1 AF E0 E16 EE Eg HA2 HE2 HP1 HX HZ PL ZK ZP;lia.
Qed.
Theorem passO g : Z.of_N g = FbV -> (5 <= g)%N -> passB1 p (m0 + 5) K Gs g = true.
Proof.
  intros Eg G5. pose proof (Yo_val g Eg) as Y15. destruct atomsO as (A1 & E1 & A3 & A5 & A6 & A7).
  destruct (kOf_par m0 l Hm HN HL) as [KP _]. specialize (KP Ho).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  pose proof Ho as Ho'. apply Nat.odd_spec in Ho'. destruct Ho' as [r0 Er0]. set (r := S r0). assert (Em : (S m0 = 2 * r)%nat) by (unfold r; lia).
  assert (ER : 16 ^ Z.of_nat r = 3 * a + 1).
  { rewrite A4. change 16 with (4 ^ 2). rewrite <- Z.pow_mul_r by lia. f_equal. lia. }
  destruct (oV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  assert (WS2 : (4 * N.of_nat (2 * p + 5) + 7 <= 4 ^ N.of_nat (m0 + 5))%N).
  { apply N2Z.inj_le. rewrite N2Z.inj_add, N2Z.inj_mul, p4_NZ, nat_N_Z.
    replace (Z.of_nat (m0 + 5)) with (Z.of_nat (S m0) + 4) by (clear; lia).
    rewrite Z.pow_add_r, <- A4 by (clear; lia). change (4 ^ 4) with 256. cbn [Z.of_N]. clear - Pa Am. lia. }
  assert (P1 : 256 <= P) by (clear - A3 E1; lia).
  assert (M1 : 256 * (P * E) <= P * P).
  { replace (256 * (P * E)) with (P * (256 * E)) by ring. apply Z.mul_le_mono_nonneg_l; [clear - P1; lia | exact A3]. }
  assert (M2 : 256 * P <= P * P).
  { replace (256 * P) with (P * 256) by ring. apply Z.mul_le_mono_nonneg_l; [clear - P1; lia | exact P1]. }
  assert (M3 : 0 <= P * E) by (apply Z.mul_nonneg_nonneg; clear - P1 E1; lia).
  set (Y := YsZ p K Gs g) in *.
  assert (HY0 : 0 <= Y).
  { set (pp := P * P) in *. set (pe := P * E) in *. set (p1 := P) in *. set (e1 := E) in *. clearbody pp pe p1 e1 Y. clear - Y15 M1 M2 M3 A3 E1 A5 A6 P1. lia. }
  assert (HY1 : Y < 4 ^ Z.of_nat (S (2 * p + 5))).
  { replace (Z.of_nat (S (2 * p + 5))) with (Z.of_nat p + Z.of_nat p + 6) by (clear; lia). rewrite !Z.pow_add_r by (clear; lia). change (4 ^ 6) with 4096.
    replace (P * P * 4096) with (4096 * (P * P)) by ring.
    set (pp := P * P) in *. set (pe := P * E) in *. set (p1 := P) in *. set (e1 := E) in *. clearbody pp pe p1 e1 Y. clear - Y15 M1 M2 M3 A3 E1 A5 A6 P1. lia. }
  assert (HC : (Z.to_N Y mod 4 ^ N.of_nat (S (2 * r + 5)))%N = Tv (oW r)).
  { apply cong_mod; [exact HY0 | apply oW_len |].
    pose proof (oW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : 4 ^ Z.of_nat (S (2 * r + 5)) = 4096 * 16 ^ Z.of_nat r).
    { replace (Z.of_nat (S (2 * r + 5))) with (2 * Z.of_nat r + 6) by (clear; lia). rewrite Z.pow_add_r, Z.pow_mul_r by (clear; lia). change (4 ^ 2) with 16. change (4 ^ 6) with 4096. ring. }
    replace (15 * (Y - Z.of_N (Tv (oW r)))) with
      (P * (47040 * P - 167040 * E + 390) + (- 261) * (4 * E) + (-6) * 4 ^ Z.of_nat (S (2 * r + 5))).
    2: { rewrite EP, ER. replace (P * (47040 * P - 167040 * E + 390)) with (47040 * (P * P) - 167040 * (P * E) + 390 * P) by ring.
         rewrite ER in HT. set (TV := Z.of_N (Tv (oW r))) in *.
         set (pp := P * P) in *. set (pe := P * E) in *. set (p1 := P) in *. set (e1 := E) in *. set (aa := a) in *.
         clearbody TV pp pe p1 e1 aa Y. clear - Y15 HT. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|].
    - apply Z.divide_mul_l. apply p4_dvd. clear - Em KP Pa Am. lia.
    - apply Z.divide_mul_r. rewrite p16_4.
      replace (4 * 4 ^ Z.of_nat (2 * k)) with (4 ^ Z.of_nat (S (2 * k))) by (rewrite (Nat2Z.inj_succ (2 * k)), Z.pow_succ_r by (clear; lia); reflexivity).
      apply p4_dvd. clear - Em KP Pa Am. lia.
    - apply Z.divide_mul_r. apply Z.divide_refl. }
  assert (Hx4 : (Z.to_N Y mod 4)%N = 0%N).
  { pose proof (mod_pow_le (Z.to_N Y) 1 (S (2 * r + 5)) ltac:(clear; lia)) as H4. rewrite HC in H4. change (4 ^ N.of_nat 1)%N with 4%N in H4.
    rewrite <- H4. apply Tv_mod4. }
  assert (Hn2 : (S (length (oV r)) <= 2 * r + 5)%nat) by (rewrite LV; clear; lia).
  rewrite EW in HC.
  destruct (win_mod _ _ _ _ _ HC Hn2 NV ltac:(discriminate)) as [WL WD]. rewrite LV in WL, WD.
  assert (E5 : (m0 + 5)%nat = S (2 * r + 3)) by (clear - Em; lia).
  rewrite E5. unfold passB1. cbv zeta. fold Y. apply and9'.
  - apply Z.leb_le. exact HY0.
  - apply N.eqb_eq. exact Hx4.
  - apply N.ltb_lt. apply N2Z.inj_lt. rewrite Z2N.id, p4_Z by exact HY0. exact HY1.
  - reflexivity.
  - apply Nat.leb_le. clear - Em KP Pa Am. lia.
  - exact WD.
  - rewrite WL. exact OB.
  - apply N.leb_le. rewrite <- E5. exact WS2.
  - apply N.leb_le. exact G5.
Qed.
End RealO.
#[local] Unset Default Proof Using.
End lin3e76_odd.

Module lin3e76_stop.
Import lin3r_rules lin3e23_body lin3e23_seq lin3e25_body lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq lin3e55_off lin3e56_memo lin3e63_step
 lin3e67_step lin3e67_lock lin3e70_chk lin3e22_stop lin3e71_step lin3e74_cyc lin3e74_ctr lin3e55_chk lin3e72_num lin3e76_num.
#[local] Set Default Proof Using "All".
Section StopE.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation M2 := (S (S (lp l))).
Local Notation u := (4 ^ Z.of_nat (lp l - 1)).
Local Notation Fk := (16 ^ Z.of_nat (kOf l - 1)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation G1 := (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation EV1 := (EvEF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation EV2 := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation h1 := (Z.to_N (aF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)) - 2)).
Lemma HNe : NumL l. Proof using HR. exact (proj1 (proj2 HR)). Qed.
Lemma HLe : LockedL m0 l. Proof using HR. exact (proj1 (proj2 (proj2 HR))). Qed.
Definition oE (Fb : N) : EvOut :=
  mkOut (eE p c k gA gB) (st1E p c k gA gB) (aF M2 (p - 1) G1) (gF M2 (p - 1) G1 Fb) (e2E p c k gA gB) (st3E p c k gA gB h1) (st2E p c k gA gB).
Theorem even_out_val Fb : FbReal m0 l Fb ->
  oe (oE Fb) = z /\ ost1 (oE Fb) = 16 * z - 282 * Lm + 2070 * a + 502 /\
  oa1 (oE Fb) = EV1 + 16 * z + 104 * Lm + 2208 * a + 682 /\
  og1 (oE Fb) = Z.of_N Fb - EV1 - 6 * Z.of_nat p - 20 /\
  15 * og1 (oE Fb) = 57600 * (u * u) + 10690560 * (u * Fk) - 1830 * u + 16704 * Fk - 6060 * a - 1944 /\
  oe2 (oE Fb) = - 16 * z - 102 * Lm - 2426 * a - 736 /\
  ost3 (oE Fb) = EV1 - 48 * z - 310 * Lm - 7082 * a - 2156 /\
  ost2 (oE Fb) = 64 * z + 24 * Lm + 8934 * a + 2602 /\
  mRzF p (oe (oE Fb)) = 24 * Lm - 2070 * a - 595 - 15 * z /\
  Z.of_N (G1F p (ost1 (oE Fb))) = 16 * z + 102 * Lm + 2070 * a + 622 /\
  Z.of_N (G1F p (ost2 (oE Fb))) = 64 * z + 408 * Lm + 8934 * a + 2722 /\
  Z.of_N (Fb2F p (ost3 (oE Fb))) = EV1 - 48 * z - 312 * Lm - 6944 * a - 2124 /\
  YF M2 p (G1F p (ost2 (oE Fb))) (Fb2F p (ost3 (oE Fb))) = EV2 - EV1 + 48 * z + 312 * Lm + 6944 * a + 2128 /\
  15 * EV1 = 4096 * (u * u) - 11403264 * (u * Fk) - 122880 * (u * a) - 39936 * u - 76 /\
  15 * EV2 = 65536 * (u * u) - 182452224 * (u * Fk) - 1505280 * (u * a) - 489216 * u - 76 /\
  15 * z = - 22272 * Fk - 120 * u - 2310 * a - 678 /\ 3 * Lm + 1 = 4 * u /\ u = 768 * (a * Fk) + 256 * Fk.
Proof.
  intro HF. pose proof HNe as HN. pose proof HLe as HL.
  destruct (numE m0 l Hm He HN HL) as (M1 & _ & M3 & _ & M5 & M6 & EG & _).
  destruct (eE_val m0 l Hm He HN HL) as [EE _]. destruct (st1_val m0 l Hm He HN HL) as [S1 EG1].
  destruct (h1_ok m0 l Hm He HN HL) as (_ & EFb & _). pose proof (a1_val m0 l Hm He HN HL) as EA.
  destruct (factsR m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & A3 & V1 & V2).
  destruct (atoms m0 l Hm He HN HL) as (_ & _ & _ & _ & A5 & A6 & _).
  unfold oE. cbn [oe ost1 oa1 og1 oe2 ost3 ost2].
  split; [exact EE|]. split; [exact S1|]. split; [exact EA|]. split; [exact (g1_val m0 l Hm He HN HL Fb)|].
  split; [exact (g1_15 m0 l Hm He HN HL Fb HF)|]. split; [exact M3|].
  split; [rewrite M5, EA; (clear - A21 A3 A5 A6 EA EE EG La Pa V1;lia)|]. split; [exact M6|]. split; [exact M1|]. split; [exact EG1|]. split; [exact EG|].
  split; [rewrite <- FbT_eq; exact EFb|].
  split; [rewrite <- FbT_eq; exact (proj1 (Y_val m0 l Hm He HN HL _ EFb))|].
  split; [exact (EV1_15 m0 l Hm He HN HL)|]. split; [exact (EV2_15 m0 l Hm He HN HL)|]. split; [exact A6|]. split; [exact A3 | exact A5].
Qed.
Theorem stop_even_real Fb R : FbReal m0 l Fb -> Fin R ->
  StopSt l Fb R -[tm]->+ EvEndZ p k gA gB KAc (oE Fb) R.
Proof.
  intros HF HFin. pose proof HNe as HN. pose proof HLe as HL.
  destruct HR as ((HKA & HKB & MA & MB & _) & _ & _ & HNA).
  pose proof (evenE m0 l Hm He HN HL Fb HNA HF) as HE.
  pose proof (evenChk_ok p c k gA gB Fb (lNA l) 0 (WR m0) KAc KBc (oE Fb) R HE HKA HKB MA (MB (Z.to_nat 0)) HFin) as X.
  destruct (levC m0 l ltac:(lia) HN HL) as (EUA & _).
  unfold StopSt. rewrite <- EUA. exact X.
Qed.
Variable k0 : nat.
Hypothesis Hk0 : (k0 < kOf l)%nat.
Local Notation FbK Fb0 := (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) k0 Fb0 (kOf l - k0)).
Local Notation RSK Fb0 R0 := (RS (lp l) (Z.to_nat (lgA l)) (Z.to_nat (lgB l)) (xqN (m0 + 2)) k0 Fb0 R0 (kOf l - k0)).
Lemma FbK_real Fb0 : FbReal m0 l (FbK Fb0).
Proof. exact (proj1 (FbK_val m0 l ltac:(lia) HR k0 Hk0 Fb0)). Qed.
Theorem stop_even_ctr jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l k0 Fb0 ->
  SA p KAc gAn gBn k0 Fb0 R0 -[tm]->+ EvEndZ p k gA gB KAc (oE (FbK Fb0)) (RSK Fb0 R0).
Proof.
  intros HW HF HG. eapply evstep_progress_trans; [exact (stop_real m0 l ltac:(lia) HR k0 Hk0 jw j0 Fb0 R0 HW HF HG)|].
  apply stop_even_real; [apply FbK_real | apply lin3e25_body.Fin_RS; exact HF].
Qed.
End StopE.
#[local] Unset Default Proof Using.
Section SeqE.
Variable n : nat.
Hypothesis Ho : Nat.odd n = true.
Lemma n_ev : (2 <= S n)%nat /\ Nat.even (S n) = true.
Proof using Ho. split; [destruct n; [discriminate | lia]|]. rewrite Nat.even_succ. exact Ho. Qed.
End SeqE.
End lin3e76_stop.
