From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e16_child lin3s7_blk lin3e23_seq lin3e65_const lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e67_step lin3e55_chk lin3e36_res lin3e71_step lin3e58_eb lin3e77_real lin3e95_even lin3e95_end lin3e51_wakef lin3r20_round lin3e98_real lin3e106_cons lin3e106_kc lin3e72_num lin3e72_run lin3e76_num lin3e76_stop lin3e76_gap lin3e70_chk lin3e70_child lin3e70_step lin3e70_real lin3e65_child lin3e69_lci lin3e69_seq lin3e35_cst lin3e35_kap lin3e84_odd.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
#[local] Set Default Proof Using "All".
Section EvenLevel.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Variable Fb : N.
Hypothesis HF : FbReal m0 l Fb.
Local Notation p := (lp l).
Local Notation a := (aL m0).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation M2 := (S (S (lp l))).
Local Notation EV1 := (EvEF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation EV2 := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation G1s := (G1F (lp l) (ost2 (oE l Fb))).
Local Notation F2s := (Fb2F (lp l) (ost3 (oE l Fb))).
Local Notation F := (FF (2 * lp l + 4)).
Definition KspE : Z := EV1 + 16 * z + 104 * Lm + 1944 * a + 600.
Lemma ksp_even : Z.of_N (Z.to_N (cntF M2 p G1s F2s) + 3) + Z.of_N (lin3s7_blk.cellsW (ZfE l Fb)) = KspE.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (spec_even m0 l Hm He HR Fb HF) as (_ & _ & _ & HLn & _ & _ & EC).
  destruct (even_out_val m0 l Hm He HR Fb HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EF2 & _).
  destruct (lin3e72_num.tailE m0 l Hm He HN HL) as (_ & _ & Eq & _ & _ & EGt & ESt).
  pose proof (qKz_p m0 l Hm He HN HL) as EK.
  destruct (lin3e76_num.factsR m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & _ & V1 & _).
  pose proof (lin3e35_cst.cellsW_le (ZfE l Fb)) as CL. rewrite HLn in CL.
  unfold KspE, cntF. cbv zeta.
  change (G1F (lp l) (ost2 (oE l Fb))) with (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l)) in *.
  rewrite Eq, EGt, ESt, EK. rewrite EC in *.
  set (cw := lin3s7_blk.cellsW (wJF M2 p _ _)) in *. clearbody cw. lia.
Qed.
Lemma Hm1e : (1 <= m0)%nat. Proof. lia. Qed.
Lemma P0e : P0K (m0 + 2) = (2 * p + 3)%nat.
Proof. pose proof HR as (_ & HN & HL & _). exact (lin3e76_gap.P0K_real m0 l Hm1e HN HL). Qed.
Lemma zcgen_even (g : nat) (need : Z) :
  ZcGen (Z.to_N (cntF M2 p G1s F2s) + 3) (lin3s7_blk.cellsW (ZfE l Fb)) 0 (N.to_nat (gapEnd (m0 + 2) (kOf l - i0K (m0 + 2)) 4))
        (P0K (m0 + 2)) (2 * p + 5) (4 * p + 11) g need
  = KspE + 3 * Z.of_N (GK (m0 + 2) (kOf l)) + 16 * Z.of_nat p + 44 + Z.of_nat g + need.
Proof.
  pose proof ksp_even as EK. pose proof (gap_even m0 l Hm He HR) as EG.
  pose proof (kap2_P0 (m0 + 2) ltac:(lia)) as K1. pose proof (kap2_q (m0 + 2) ltac:(lia)) as K2. rewrite P0e in K1, K2.
  replace (2 * (2 * p + 3) + 5)%nat with (4 * p + 11)%nat in K2 by lia.
  unfold ZcGen. rewrite P0e, K1, K2, N_nat_Z, EG. lia.
Qed.
Lemma need_even (I : Z) :
  4 * I + 28 + 2 * Z.of_nat (S (4 * p + 11)) + Z.of_N (gB (S (4 * p + 11)) 0) + Z.of_N (lin3e58_eb.cOvN (S (4 * p + 11)))
  = 4 * I + 12 * Z.of_nat p + 68.
Proof.
  pose proof (gB_Sq0 (m0 + 2) ltac:(lia)) as K1. pose proof (cOvN_Sq (m0 + 2) ltac:(lia)) as K2. rewrite P0e in K1, K2.
  replace (2 * (2 * p + 3) + 5)%nat with (4 * p + 11)%nat in K1, K2 by lia. rewrite K1, K2. lia.
Qed.
Lemma tA_even : 15 * tAzE l =
  22 * F ^ 2 - 120 * (Z.of_nat (2 * p + 4) + 3) * (F + 1) - 127 - 30 * F * (80 * a + 28 - 8 * Z.of_nat p - 30)
  + 5 * (3 * (64 * z + 416 * Lm + 8888 * a + 2714) + 3 * (EV2 - 80 * a - 26) + 2 * F + 60 * Z.of_nat p + 238) + 90.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (lin3e72_num.tailE m0 l Hm He HN HL) as (_ & _ & Eq & _ & _ & EGt & ESt).
  pose proof (qKz_p m0 l Hm He HN HL) as EK. destruct (hb_ok m0 l Hm He HN HL) as (_ & EFb & _).
  pose proof (YzL_all m0 l Hm He HN HL) as EY.
  destruct (N15E_div (lp l) (lc l) (kOf l) (lgA l) (lgB l)) as [w E].
  unfold tAzE. rewrite E. replace (15 * w) with (w * 15) by ring. rewrite Z.div_mul by lia.
  unfold N15E, UcR, cntE in E. cbv zeta in E. rewrite EY, EFb, Eq, EGt, ESt, EK in E.
  replace (15 * (w + 6)) with (15 * w + 90) by ring. rewrite <- E. ring.
Qed.
Lemma F_4 : exists F1, F = 4 * F1 /\ 0 < F1.
Proof.
  exists (4 ^ Z.of_nat (2 * p + 4 + 1)). unfold FF. split; [|apply Z.pow_pos_nonneg; lia].
  replace (Z.of_nat (2 * p + 4 + 2)) with (Z.succ (Z.of_nat (2 * p + 4 + 1))) by lia. rewrite Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma a_mod4 : a mod 4 = 1.
Proof.
  pose proof HR as (_ & HN & HL & _). pose proof (lev_a4 m0 l Hm1e HN HL) as A4.
  replace (S m0) with (2 + (m0 - 1))%nat in A4 by lia. rewrite Nat2Z.inj_add, Z.pow_add_r in A4 by lia. change (4 ^ Z.of_nat 2) with 16 in A4.
  set (X := 4 ^ Z.of_nat (m0 - 1)) in *. clearbody X. lia.
Qed.
Lemma a1_mod4 : aL (S m0) mod 4 = 1.
Proof. unfold aL. cbn [Lp]. lia. Qed.
Lemma Lm_mod4 : Lm mod 4 = 1.
Proof.
  pose proof HR as (_ & HN & HL & _). pose proof (lvE_p3 m0 l Hm He HN HL) as Hp.
  replace (p - 1)%nat with (S (p - 2)) by lia. rewrite LN_S. lia.
Qed.
Lemma EV_mod4 : EV1 mod 4 = 0 /\ EV2 mod 4 = 0.
Proof.
  destruct (even_out_val m0 l Hm He HR Fb HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & _).
  set (u := 4 ^ Z.of_nat (lp l - 1)) in *. set (Fk := 16 ^ Z.of_nat (kOf l - 1)) in *.
  set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *.
  clearbody uu uf ua u. set (e1 := EV1) in *. set (e2 := EV2) in *. clearbody e1 e2. lia.
Qed.
Lemma tA_mod4 : tAzE l mod 4 = 3.
Proof.
  pose proof tA_even as E. destruct F_4 as (F1 & EF & _). destruct EV_mod4 as [_ E2].
  pose proof HR as (_ & HN & HL & _). destruct (lvE_pa m0 l Hm He HN HL) as [Pa _].
  rewrite EF in E.
  replace (22 * (4 * F1) ^ 2) with (4 * (88 * (F1 * F1))) in E by ring.
  replace (120 * (Z.of_nat (2 * p + 4) + 3) * (4 * F1 + 1)) with (4 * (30 * ((Z.of_nat (2 * p + 4) + 3) * (4 * F1 + 1)))) in E by ring.
  replace (30 * (4 * F1) * (80 * a + 28 - 8 * Z.of_nat p - 30)) with (4 * (30 * (F1 * (80 * a + 28 - 8 * Z.of_nat p - 30)))) in E by ring.
  set (X1 := F1 * F1) in *. set (X2 := (_ + 3) * (4 * F1 + 1)) in *. set (X3 := F1 * (_ - 30)) in *.
  set (T := tAzE l) in *. set (e2 := EV2) in *. set (zz := z) in *. set (lm := Lm) in *. set (aa := a) in *.
  clearbody X1 X2 X3 T e2 zz lm aa. lia.
Qed.
Lemma bneed_even : Z.of_N (bneed (P0K (m0 + 2))) = 8 * LN_ (2 * p + 3) + 1 - 3 * Z.of_nat (2 * p + 3) /\ Z.of_N (bneed (P0K (m0 + 2))) mod 4 = 0.
Proof.
  pose proof HR as (_ & HN & HL & _). destruct (lvE_pa m0 l Hm He HN HL) as [Pa _].
  rewrite P0e. unfold bneed. rewrite lin3e0_fastphi.LpF_eq. pose proof (LpN_lin (2 * p + 3)) as HL4. unfold LN_.
  split; [lia|]. set (L := LpN (2 * p + 3)) in *. clearbody L. lia.
Qed.
Definition ClE : Z := KspE + 3 * Z.of_N (GK (m0 + 2) (kOf l)) + 28 * Z.of_nat p + 112.
Definition ZcE (g : nat) (I : Z) : Z := ClE + Z.of_nat g + 4 * I.
Definition LamE (g : nat) (I : Z) : Z := tAzE l - eAz (S m0) - ZcE g I - 1.
Lemma ClE_mod4 : ClE mod 4 = 0.
Proof.
  pose proof HR as (_ & HN & HL & _). destruct (GK_mod4 m0 l (kOf l) Hm1e HN HL) as [gk EG].
  destruct EV_mod4 as [E1 _]. pose proof a_mod4 as Ea. pose proof Lm_mod4 as El.
  unfold ClE, KspE. rewrite EG. set (e1 := EV1) in *. set (zz := z) in *. set (lm := Lm) in *. set (aa := a) in *. clearbody e1 zz lm aa. lia.
Qed.
Lemma ClE_pos : 0 <= ClE.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (lin3e76_num.factsR m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & _ & V1 & _).
  unfold ClE, KspE. pose proof (N2Z.is_nonneg (GK (m0 + 2) (kOf l))). lia.
Qed.
Theorem lamE_mod4 g I : (g mod 4 = 1)%nat -> LamE g I mod 4 = 0.
Proof.
  intro Hg. pose proof ClE_mod4 as EC. pose proof tA_mod4 as ET. pose proof a1_mod4 as Ea.
  assert (Hg' : Z.of_nat g mod 4 = 1) by (change 4 with (Z.of_nat 4); rewrite <- Nat2Z.inj_mod, Hg; reflexivity).
  unfold LamE, ZcE, eAz. set (T := tAzE l) in *. set (C := ClE) in *. set (a1 := aL (S m0)) in *. clearbody T C a1. lia.
Qed.
Lemma g_mod4 (g : nat) : (N.to_nat (bneed (P0K (m0 + 2))) <= g)%nat -> ((g - N.to_nat (bneed (P0K (m0 + 2)))) mod 4 = 1)%nat -> (g mod 4 = 1)%nat.
Proof.
  intros Hb Hg. destruct bneed_even as [_ Eb]. set (b := bneed _) in *. clearbody b.
  assert (Eb' : (N.to_nat b mod 4 = 0)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, N_nat_Z. exact Eb. }
  set (bn := N.to_nat b) in *. clearbody bn. clear Eb.
  pose proof (Nat.div_mod_eq bn 4) as D1. pose proof (Nat.div_mod_eq (g - bn) 4) as D2. pose proof (Nat.div_mod_eq g 4) as D3.
  pose proof (Nat.mod_upper_bound g 4 ltac:(lia)). lia.
Qed.
Lemma zcE_ge g I : 0 <= I -> Z.of_nat g <= ZcE g I.
Proof. intro HI. pose proof ClE_pos. unfold ZcE. lia. Qed.
Lemma zcE_le g I (h : nat) : 4 * I + 12 * Z.of_nat p + 68 <= Z.of_nat h -> ZcE g I <= ClE + Z.of_nat g + Z.of_nat h - 12 * Z.of_nat p - 68.
Proof. intro H. unfold ZcE. lia. Qed.
Theorem zcE_F g I : 0 <= I -> 16 * F <= Z.of_nat g + 1 -> 16 * F <= ZcE g I + 1.
Proof. intros HI HF0. pose proof (zcE_ge g I HI). lia. Qed.
Theorem lamE_ge4 g I (h : nat) : 4 * I + 12 * Z.of_nat p + 68 <= Z.of_nat h ->
  ClE + Z.of_nat g + Z.of_nat h + 4 <= tAzE l + 178 * aL (S m0) + 12 * Z.of_nat p + 120 -> 4 <= LamE g I.
Proof. intros H1 H2. pose proof (zcE_le g I h H1). unfold LamE, eAz. lia. Qed.
End EvenLevel.
