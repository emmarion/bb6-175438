From L3 Require lin3e17_law lin3m2_ahalf lin3m3_ovf.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e16_child lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_first lin3e29_chain lin3e29_m3 lin3e31_cert lin3e56_memo lin3e63_step lin3e65_const lin3e65_child lin3e65_tp lin3e65_lock lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e69_stop lin3e69_size lin3e35_kap lin3e35_cst.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation G := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Local Notation T := (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l)))).
Local Notation Sv := (EvES (lp l) (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))) + 2)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation F := (FF (2 * lp l + 4)).
Lemma F_Q : F = 4096 * Q /\ 3 * LN_ (2 * p + 4) + 1 = 1024 * Q.
Proof.
  split.
  - unfold FF. replace (Z.of_nat (2 * p + 4 + 2)) with (2 * Z.of_nat p + 6) by lia.
    rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (4 ^ 2) with 16. change (4 ^ 6) with 4096. ring.
  - pose proof (lin3e17_law.LpN_Z (2 * p + 4)) as E. unfold LN_.
    replace (Z.of_nat (S (2 * p + 4))) with (2 * Z.of_nat p + 5) in E by lia.
    rewrite Z.pow_add_r, Z.pow_mul_r in E by lia. change (4 ^ 2) with 16 in E. change (4 ^ 5) with 1024 in E. lia.
Qed.
Lemma N15_lb : 15 * (F * F) <= N15f p c K gA gB kk.
Proof.
  destruct F_Q as [EF _]. destruct (Q_bd m0 l Hm HN HL) as (Q0 & Q1 & _). pose proof (lev_pa m0 l Hm HN HL) as Pa.
  pose proof (lev_am m0 l Hm HN HL) as Am. destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  unfold N15f, UcR. rewrite (Yg_val m0 l Hm HN HL), EFb, Z.pow_2_r.
  pose proof (ucr_lb (Z.of_nat (2 * p + 4) + 3) F ltac:(lia) ltac:(lia) ltac:(lia)) as HU.
  assert (HY : 0 <= F * (288 * a + 98)) by (apply Z.mul_nonneg_nonneg; lia).
  replace (30 * F * (80 * a + 28 - 8 * Z.of_nat p - 30)) with (- 30 * (F * (288 * a + 98))) by (rewrite Pa; ring).
  pose proof (N2Z.is_nonneg (cwF K)). pose proof (N2Z.is_nonneg G). pose proof (N2Z.is_nonneg (absQ (6 * LpN p - 4) (dtsN p))).
  set (x1 := Z.of_N (cwF K)) in *. set (x2 := Z.of_N G) in *. set (x3 := Z.of_N (absQ (6 * LpN p - 4) (dtsN p))) in *.
  set (FF2 := F * F) in *. set (y := F * (288 * a + 98)) in *. set (ss := Sv) in *. set (u := 120 * (Z.of_nat (2 * p + 4) + 3) * (F + 1)) in *.
  set (f := F) in *. set (qq := Q) in *. clearbody x1 x2 x3 FF2 y ss u f qq. lia.
Qed.
Lemma tA_lb : F * F + 6 <= tAz l.
Proof. pose proof N15_lb as H. unfold tAz. set (n := N15f p c K gA gB kk) in *. set (FF2 := F * F) in *. clearbody n FF2. lia. Qed.
Lemma life_bd : 0 <= lifeSZ p K G /\ lifeSZ p K G <= Sv + 10 * Z.of_nat p + 26.
Proof.
  destruct (Sv_bd m0 l Hm HN HL) as [S0 _]. destruct (Q_bd m0 l Hm HN HL) as (_ & Q1 & _). pose proof (lev_am m0 l Hm HN HL) as Am.
  unfold lifeSZ. replace (2 * p + 5)%nat with (S (2 * p + 4)) by lia. rewrite cells0_k.
  pose proof (kapG_le 1 (2 * p + 4)) as H1. unfold k1.
  set (x := kapG 1 (2 * p + 4)) in *. set (ss := Sv) in *. set (qq := Q) in *. clearbody x ss qq. lia.
Qed.
Lemma Fb1_val t : F * F + 6 <= t ->
  Z.of_N (FbE p c gA gB kk (t - 2)) = t + T - 32 * L - 80 * a - 38 /\
  lifeSZ p K G + 8 * LN_ (2 * p + 4) + 4200 <= t + T - 32 * L - 80 * a - 38.
Proof.
  intro Ht. destruct (levC m0 l Hm HN HL) as (_ & _ & _ & _ & _ & _ & EKd & _).
  destruct F_Q as [EF EL2]. destruct (Q_bd m0 l Hm HN HL) as (Q0 & Q1 & _). pose proof (lev_pa m0 l Hm HN HL) as Pa.
  pose proof (lev_am m0 l Hm HN HL) as Am. destruct (T_bd m0 l Hm HN HL) as [T0 _]. destruct (Sv_bd m0 l Hm HN HL) as [_ S1].
  destruct life_bd as [_ LB]. pose proof (sq_lb F Q EF ltac:(lia)) as HF2.
  unfold FbE. rewrite (eEnd_val m0 l Hm HN HL), EKd.
  set (FF2 := F * F) in *. set (ss := Sv) in *. set (qq := Q) in *. set (tt := T) in *. set (lf := lifeSZ p K G) in *. set (L2 := LN_ (2 * p + 4)) in *.
  clearbody FF2 ss qq tt lf L2. split; lia.
Qed.
Section Odd.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HNA : lNA l <= WB p.
Lemma pref_ok t : F * F + 6 <= t ->
  prefB p c K gA gB (lNA l) 0 kk (m0 + 5) (m0 + 5) (m0 + 6) (Z.to_N t) = true /\ roomZ l t = true.
Proof.
  intro Ht. destruct (Fb1_val t Ht) as [EFb HFb].
  destruct (levC m0 l Hm HN HL) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct F_Q as [EF EL2]. destruct (Q_bd m0 l Hm HN HL) as (Q0 & Q1 & _). pose proof (lev_pa m0 l Hm HN HL) as Pa.
  pose proof (lev_am m0 l Hm HN HL) as Am. destruct (T_bd m0 l Hm HN HL) as [T0 T1]. destruct (Sv_bd m0 l Hm HN HL) as [S0 S1].
  destruct life_bd as [LB0 LB]. pose proof (sq_lb F Q EF ltac:(lia)) as HF2. pose proof (lev_Lp m0 l Hm HN HL) as Lp16.
  destruct (z_closed m0 l Hm HN HL 0) as [A0 B0]. destruct (z_closed m0 l Hm HN HL 1) as [A1 _].
  change (16 ^ Z.of_nat 0) with 1 in A0. change (16 ^ Z.of_nat 1) with 16 in A1.
  assert (Et : Z.of_N (Z.to_N t) = t) by (set (FF2 := F * F) in *; clearbody FF2; lia).
  pose proof (lin3m2_ahalf.cOv_spec (2 * p + 5)) as [HO _]. rewrite <- lin3m3_ovf.cOvN_eq in HO.
  destruct (stats m0 p (lev_p m0 l Hm HN HL)) as (_ & _ & _ & _ & _ & Edb).
  pose proof (U16c_k (2 * p + 4) ltac:(lia)) as EU. pose proof (N2Z.is_nonneg (kapG 3 (2 * p + 4))) as K3. unfold k3 in EU.
  assert (HS : lin3e29_chain.stopB p (m0 + 5) (m0 + 5) (m0 + 6) K G (FbE p c gA gB kk (Z.of_N (Z.to_N t) - 2)) = true).
  { apply (stopB_odd m0 l Hm HN HL _ Ho). rewrite Et. apply N2Z.inj_le. rewrite EFb. change (Z.of_N 4100) with 4100.
    set (lf := lifeSZ p K G) in *. set (L2 := LN_ (2 * p + 4)) in *. unfold LN_ in *. clearbody lf. lia. }
  split.
  - unfold prefB. cbv zeta. fold G. rewrite HS. unfold roomB, endB. rewrite Et, !(eEnd_val m0 l Hm HN HL), (aSZ_val m0 l Hm HN HL), EFb, EUB, EKd, EWA, EWB, ECA, ECB.
    set (FF2 := F * F) in *. set (ss := Sv) in *. set (qq := Q) in *. set (tt := T) in *. set (lf := lifeSZ p K G) in *. set (L2 := LN_ (2 * p + 4)) in *.
    set (za0 := zA p c gA gB 0) in *. set (zb0 := zB p c gA gB 0) in *. set (za1 := zA p c gA gB 1) in *.
    set (ov := lin3m3_ovf.cOvN (2 * p + 5)) in *. set (na := lNA l) in *.
    clearbody FF2 ss qq tt lf L2 za0 zb0 za1 ov na. clear HS.
    rewrite andb_true_r. repeat (apply andb_true_intro; split); first [apply N.leb_le | apply Z.leb_le]; lia.
  - unfold roomZ, gSZ. rewrite EFb, Edb, EU.
    set (FF2 := F * F) in *. set (ss := Sv) in *. set (qq := Q) in *. set (tt := T) in *. set (lf := lifeSZ p K G) in *.
    set (x3 := Z.of_N (kapG 3 (2 * p + 4))) in *. set (ov := lin3m3_ovf.cOvN (2 * p + 5)) in *. unfold LN_ in *. set (L2 := Z.of_N (LpN (2 * p + 4))) in *.
    clearbody FF2 ss qq tt lf L2 x3 ov. clear HS.
    apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.
End Odd.
End Real.
#[local] Unset Default Proof Using.
Lemma and16 (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 : bool) :
  b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true -> b7 = true -> b8 = true -> b9 = true -> b10 = true ->
  b11 = true -> b12 = true -> b13 = true -> b14 = true -> b15 = true -> b16 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11 && b12 && b13 && b14 && b15 && b16 = true.
Proof. intros. subst. reflexivity. Qed.
Theorem stepO_real m0 l kr k0c j h1 r1 k2 : (1 <= m0)%nat -> Nat.odd m0 = true ->
  lvSt l -> NumL l -> LockedL m0 l -> lNA l <= WB (lp l) ->
  certF2B (2 * lp l + 4) (Z.to_N (80 * aL m0 + 28)) kr k0c j h1 r1 k2 = true ->
  lvSt (nextO (S m0) l) /\ NumL (nextO (S m0) l) /\ LockedL (S m0) (nextO (S m0) l).
Proof.
  intros Hm Ho HS HN HL HNA HC.
  apply (stepL_all m0 (mkW (m0 + 5) (m0 + 5) (m0 + 6) (m0 + 5) (m0 + 5) (m0 + 6) kr k0c j h1 r1 k2) l HS HN HL).
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (tA_lb m0 l Hm HN HL) as HtA.
  assert (Htp : FF (2 * lp l + 4) * FF (2 * lp l + 4) + 6 <= tpz (S m0) l).
  { unfold tpz, eBz, eAz, aL. set (x := FF (2 * lp l + 4) * FF (2 * lp l + 4)) in *. clearbody x. lia. }
  destruct (pref_ok m0 l Hm HN HL Ho HNA _ Htp) as [P1 R1]. destruct (pref_ok m0 l Hm HN HL Ho HNA _ HtA) as [P2 R2].
  destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  assert (H4100 : (4100 <= Fb2L (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l) (Nat.pred (kOf l)))%N) by lia.
  pose proof (stopB_odd m0 l Hm HN HL _ Ho H4100) as S2.
  pose proof (Yg_val m0 l Hm HN HL) as EY.
  unfold oddC. cbn [wk0 wjw1 wjw wj0 wj1 wj2 wkr wk0c wj wh1 wr1 wk2].
  apply and16.
  - apply Nat.eqb_eq. exact (Qn_pk m0 (lp l) Ep).
  - apply Nat.leb_le. exact (kOf_ge2 m0 l Hm HN HL).
  - apply kOK_KfL. destruct HN as (Hp & _). exact Hp.
  - exact P1.
  - exact P2.
  - exact S2.
  - apply debB_lv.
  - apply Z.leb_le. rewrite EY. unfold aL. lia.
  - apply N.leb_le. lia.
  - rewrite EY. exact HC.
  - exact R1.
  - exact R2.
  - apply LN_all.
  - exact (lvU m0 (lp l) Ep).
  - exact (lvK m0 (lp l) Ep).
  - exact (lvG m0 (lp l) Ep).
Qed.
Lemma next_NA m l : lNA (nextO m l) <= WB (lp (nextO m l)).
Proof. unfold nextO. cbn [lNA lp]. lia. Qed.
