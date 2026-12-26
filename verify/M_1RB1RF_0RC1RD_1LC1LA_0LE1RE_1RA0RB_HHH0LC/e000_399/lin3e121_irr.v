From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_death lin3d32_climb lin3e112_eb lin3w_wipe.
From L3 Require Import lin3e78_old.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e17_law.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3d24_leftend lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3e17_val lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e65_const lin3e65_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e72_ind lin3e74_ctr lin3e74_run lin3e74_seq lin3e76_gap lin3e76_res lin3e29_chain lin3e16_res lin3e23_end lin3e71_step lin3e22_stop lin3e75_all lin3e48_abse lin3e51_wakef lin3e72_join lin3e15_psi lin3b1_jump lin3e60_c0 lin3e50_btrain lin3e85_c0 lin3e91_irr lin3e79_room lin3e76_ev lin3e74_c0 lin3e74_cyc lin3e121_c0.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section IrrL.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Hypothesis HNA2 : lNA l <= WB (lp l) - 2.
Hypothesis HSB : Z.of_N (lgSB l) <= 16 ^ Z.of_nat (lp l).
Variables (jw0 j0 : nat).
Hypothesis HW : winsB (lp l) (m0 + 5) jw0 (m0 + 2) j0 = true.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation x0 := (lin3e23_end.x0N (m0 + 2)).
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp l) (KfL (lp l)) (m0 + 2))).
Local Notation HNl := (HNl m0 l HR).
Local Notation HLl := (HLl m0 l HR).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Lemma c0_prem : win0 p (m0 + 5) jw0 x0 = true /\ (x0 < 2 * 4 ^ N.of_nat (S p))%N /\ (6 <= G0)%N /\
  Ev (wFresh (S p)) - Z.of_N (G0 - 2) = Z.of_N (x0 + 2 * 4 ^ N.of_nat (S p)).
Proof using Hm HR HNA2 HW.
  pose proof (lin3e74_c0.a_small m0 l Hm HR HNA2) as [AS A5]. pose proof (lin3e74_c0.x0_val m0 l Hm HR HNA2) as EX.
  pose proof (lin3e74_c0.G0_val m0 l Hm HR HNA2) as EG0.
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG.
  assert (Hp : (1 <= p)%nat) by (destruct HNl as (Hp & _); exact Hp).
  destruct (kOK_ok p K (kOK_KfL p Hp)) as (EE & _ & _).
  assert (E4 : Z.of_N (4 ^ N.of_nat (S p)) = 4 * P4).
  { rewrite N2Z.inj_pow, nat_N_Z, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  split.
  { unfold winsB in HW. apply andb_prop in HW as [HW1 _]. apply andb_prop in HW1 as [HW1 _]. exact HW1. }
  split; [lia|]. split; [lia|].
  rewrite EE. unfold lin3e23_end.G0Z in *. fold x0 in *. lia.
Qed.
Lemma irr_num Fb hs (n0 : N) :
  Z.of_N n0 = 16 * absI (EvEK p x0 - Z.of_N (Fb - 4)) hs + 16 + 2 * Z.of_nat (length hs + 2) + (aOf p x0 G0 - EvEK p x0)
              + Z.of_N (Fb - 4) + Z.of_N (sumN hs) ->
  (4100 <= Fb)%N -> 80 * Q <= absI (EvEK p x0 - Z.of_N (Fb - 4)) hs ->
  c0N2 l n0 = Some (Z.to_N (Fb1I m0 l Fb hs)) /\ goodb m0 l (Z.to_N (Fb1I m0 l Fb hs)) = true /\
  1280 * Q + Z.of_N Fb + Z.of_N (sumN hs) - 24 * L - 530 * a - 43 <= Fb1I m0 l Fb hs.
Proof using Hm HR HNA2 HSB.
  intros En0 HF4 HA.
  destruct (levC m0 l Hm HNl HLl) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct (z_closed m0 l Hm HNl HLl 0) as [A0 _]. change (16 ^ Z.of_nat 0) with 1 in A0.
  pose proof HLl as (_ & EgB & _). pose proof (lin3e74_c0.a_small m0 l Hm HR HNA2) as [AS A5]. pose proof (lev_pa m0 l Hm HNl HLl) as Pa.
  pose proof (lev_L4 m0 l Hm HNl HLl) as L4. destruct (lin3e74_c0.EV0_bd m0 l Hm HR HNA2) as [EB ED].
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  pose proof (lin3e74_c0.EV0_15 m0 l Hm HR HNA2) as E15.
  pose proof (lin3e74_c0.G0_val m0 l Hm HR HNA2) as EG0.
  assert (Hp : (1 <= p)%nat) by (destruct HNl as (Hp & _); exact Hp).
  destruct (kOK_ok p K (kOK_KfL p Hp)) as (_ & EaK & _).
  rewrite EaK, (aK_val m0 l Hm HNl HLl) in En0.
  rewrite Z2N.id in En0 by lia. rewrite EG0 in En0.
  assert (M : 0 <= P4 * (76 + 160 * a)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M2 : 0 <= P4 * (828 + 1440 * a)) by (apply Z.mul_nonneg_nonneg; lia).
  unfold gBk in EgB.
  set (AA := absI (EvEK p x0 - Z.of_N (Fb - 4)) hs) in *.
  assert (EFb : Fb1I m0 l Fb hs = Z.of_N n0 - 1 - (hB0 l - gB) - cUB c - cKd c).
  { unfold Fb1I, hB0. fold AA. rewrite EUB, ECA, EKd, EWA. lia. }
  assert (LB : 1280 * Q + Z.of_N Fb + Z.of_N (sumN hs) - 24 * L - 530 * a - 43 <= Fb1I m0 l Fb hs).
  { unfold Fb1I. fold AA. lia. }
  split; [|split; [|exact LB]].
  - unfold c0N2. cbv zeta.
    assert (EhB : hB0 l = 24 * L - 9 * Z.of_nat p + 792 + 1614 * a) by (unfold hB0; rewrite ECA, EWA; lia).
    assert (Egd : gdZ p = 6 * L) by (unfold gdZ; lia).
    assert (C : ((1 <=? hB0 l) && (Z.of_N (lgSB l) <=? Z.of_N n0 - 1) && (hB0 l <=? Z.of_N n0 - 1) && (gB <=? hB0 l)
                 && (cKd c <=? Z.of_N n0 - 1 - (hB0 l - gB) - cUB c) && (lNA l <=? gdZ p))%bool = true).
    { rewrite EhB, Egd, EUB, EKd, EgB. rewrite EWB in HNA2.
      set (qq := Q) in *. set (pp := P4) in *. set (e0 := EvEK p x0) in *. set (na := lNA l) in *. set (sb := Z.of_N (lgSB l)) in *.
      set (nn := Z.of_N n0) in *. set (ss := Z.of_N (sumN hs)) in *. set (ff := Z.of_N (Fb - 4)) in *.
      assert (0 <= ss) by (unfold ss; lia). assert (0 <= ff) by (unfold ff; lia).
      clearbody qq pp e0 na sb nn ss ff AA.
      repeat (apply andb_true_intro; split); apply Z.leb_le; lia. }
    rewrite C, <- EFb. reflexivity.
  - unfold goodb. apply andb_true_intro.
    assert (0 <= Z.of_N (sumN hs)) by lia.
    set (qq := Q) in *. set (pp := P4) in *. set (e0 := EvEK p x0) in *. set (e1 := EvEK p (xqN kap 0)) in *.
    set (ss := Z.of_N (sumN hs)) in *. set (w := P4 * (828 + 1440 * a)) in *. set (u := P4 * (76 + 160 * a)) in *.
    clearbody qq pp e0 e1 ss w u AA.
    split; [apply N.leb_le | apply Z.leb_le; rewrite Z2N.id]; lia.
Qed.
Lemma irr_step4 Fb (n0 Fb1 : N) R X : c0N2 l n0 = Some Fb1 -> lin3e25_body.Fin X ->
  lin3e23_end.Start p KAc G0 Fb R -[tm]->+ lin3w_wipe.CHr 0inf (KAc ++ KA) (repeat Tp (N.to_nat n0)) X ->
  lin3e23_end.Start p KAc G0 Fb R -[tm]->+ SA p KAc gAn gBn 0 Fb1 X.
Proof using Hm HR.
  intros EN HX W1.
  destruct HR as ((HKA & HKB & MA & _ & MB0) & (Hp & HgA & HgB & HC) & _ & _).
  unfold c0N2 in EN. cbv zeta in EN.
  match type of EN with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
  apply some_inj in EN. subst Fb1.
  apply andb_prop in Eb as [Eb HNA]. apply andb_prop in Eb as [Eb HKd]. apply andb_prop in Eb as [Eb HgBh].
  apply andb_prop in Eb as [Eb Hhm2]. apply andb_prop in Eb as [Hh1 Hhm].
  apply Z.leb_le in HNA, HKd, HgBh, Hh1, Hhm, Hhm2.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  pose proof (mA0_eq p c gA gB Hp HgA HgB HC Hh1) as EM. fold (hB0 l) in EM.
  pose proof (lin3d32_climb.six_Lp p) as E6. fold (gd p) in E6. fold (gdZ p) in E6.
  replace (N.to_nat n0) with (S (N.to_nat n0 - 1))%nat in W1 by lia.
  pose proof (cycle0_gen p _ _ gAn gBn (Z.to_nat (lNA l)) (N.to_nat (lgSB l))
                (N.to_nat n0 - 1)%nat G0 Fb _ X Hp HKA HKB HX MA (MB0 _ (le_n _)) W1 ltac:(lia) ltac:(lia)) as W.
  set (mm := mA p gAn gBn 0) in *.
  rewrite EUB, EKd in W.
  replace (Z.of_nat (N.to_nat n0 - 1 - (S mm - Z.to_nat gB)) - cUB c - cKd c)
    with (Z.of_N n0 - 1 - (hB0 l - gB) - cUB c - cKd c) in W by lia.
  apply W. lia.
Qed.
Lemma irr_size Fb q : Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  4 ^ Z.of_nat q + 12 * Z.of_nat (2 * p + 4 + q + 2) <= EvEOf p x0 - Z.of_N (Fb - 4).
Proof using Hm HR HNA2.
  clear HSB HW. intro HI. change (EvEOf p x0) with (EvEK p x0).
  pose proof (lin3e74_c0.EV0_15 m0 l Hm HR HNA2) as E15. pose proof (lin3e74_c0.a_small m0 l Hm HR HNA2) as [AS A5].
  pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  assert (EQ : Q = P4 * P4) by exact (Q_P4 m0 l Hm HNl HLl).
  assert (M : 0 <= P4 * (76 + 160 * a)) by (apply Z.mul_nonneg_nonneg; lia).
  pose proof (lin3e112_eb.pow4_lin p) as PLn.
  assert (Hq : (q < 2 * p + 5)%nat).
  { destruct (Nat.lt_ge_cases q (2 * p + 5)) as [H|H]; [exact H|exfalso].
    assert (H2 : 4 ^ Z.of_nat (2 * p + 5) <= 4 ^ Z.of_nat q) by (apply Z.pow_le_mono_r; lia).
    replace (Z.of_nat (2 * p + 5)) with (Z.of_nat p + Z.of_nat p + 5) in H2 by lia.
    rewrite !Z.pow_add_r in H2 by lia. change (4 ^ 5) with 1024 in H2.
    set (qq := Q) in *. set (pp := P4) in *. set (e0 := EvEK p x0) in *. set (u := pp * (76 + 160 * a)) in *.
    set (w := 4 ^ Z.of_nat q) in *. assert (0 <= Z.of_N (Fb - 4)) by lia. set (ff := Z.of_N (Fb - 4)) in *.
    clearbody qq e0 u w ff. subst qq. lia. }
  set (qq := Q) in *. set (pp := P4) in *. clearbody qq pp. lia.
Qed.
Theorem irrL_run Fb q (g : N) rr :
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr ->
  lin3e23_end.Start p KAc G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  SA p KAc gAn gBn 0 (Z.to_N (Fb1I m0 l Fb (dtsN q)))
     (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr))
  /\ Good m0 l 0 (Z.to_N (Fb1I m0 l Fb (dtsN q))).
Proof using Hm HR HNA2 HSB HW.
  intros HF4 Hmod Hq HI Hcost HF.
  destruct c0_prem as (W0 & Hx & HG6 & ET).
  pose proof (absI_big m0 l Hm HR Fb q Hq HI) as HA.
  destruct (c0_law p (m0 + 5) jw0 x0 G0 Fb q g W0 Hx HG6 HF4 ET Hmod (irr_size Fb q HI) Hcost 0inf (KAc ++ KA) rr) as [Hn4 W1].
  set (n0 := Z.to_N (c0n0 p q x0 G0 Fb)).
  assert (En0 : Z.of_N n0 = 16 * absI (EvEK p x0 - Z.of_N (Fb - 4)) (dtsN q) + 16 + 2 * Z.of_nat (length (dtsN q) + 2)
                + (aOf p x0 G0 - EvEK p x0) + Z.of_N (Fb - 4) + Z.of_N (sumN (dtsN q))).
  { unfold n0. rewrite Z2N.id by lia. unfold c0n0. rewrite dtsN_length. reflexivity. }
  destruct (irr_num Fb (dtsN q) n0 En0 HF4 HA) as (EN & EG & _).
  split; [|exact (goodb_ok _ _ _ EG)].
  set (X := fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)) in *.
  assert (HX : lin3e25_body.Fin X) by (apply Fin_fzB, (lin3e25_body.Fin_app [S1]), lin3e25_body.Fin_pow, HF).
  apply (irr_step4 Fb n0 _ _ X EN HX).
  replace (N.to_nat n0) with (Z.to_nat (c0n0 p q x0 G0 Fb)) by (unfold n0; lia). exact W1.
Qed.
Lemma irrL_room Fb hs : 80 * Q <= absI (EvEK p x0 - Z.of_N (Fb - 4)) hs ->
  exists G : nat, Z.to_nat (gapZ p c K kap gA gB (Z.to_N (Fb1I m0 l Fb hs)) 0) = (4 + G)%nat /\
    lin3d27_death.Kd (P0K kap) <= Z.of_nat G - lin3d25_comp.Uout (P0K kap) /\
    Z.of_nat G - lin3d25_comp.Uout (P0K kap) - lin3d27_death.Kd (P0K kap) = gDeath m0 l Fb hs /\ 0 <= gDeath m0 l Fb hs.
Proof using Hm HR HNA2 HSB.
  intros HA.
  pose proof (lin3e74_c0.a_small m0 l Hm HR HNA2) as [AS A5]. pose proof (lev_pa m0 l Hm HNl HLl) as Pa.
  pose proof (lev_L4 m0 l Hm HNl HLl) as L4. destruct (lin3e74_c0.EV0_bd m0 l Hm HR HNA2) as [EB ED].
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  pose proof (lin3e74_c0.EV0_15 m0 l Hm HR HNA2) as E15.
  assert (LB : 1280 * Q + Z.of_N Fb + Z.of_N (sumN hs) - 24 * L - 530 * a - 43 <= Fb1I m0 l Fb hs).
  { unfold Fb1I. set (AA := absI (EvEK p x0 - Z.of_N (Fb - 4)) hs) in *. lia. }
  pose proof (KdU_bnd (P0K kap) ltac:(unfold P0K; lia)) as KU.
  pose proof (lin3e17_law.LpN_Z (P0K kap)) as ELP.
  replace (Z.of_nat (S (P0K kap))) with (4 + (Z.of_nat p + Z.of_nat p)) in ELP by (rewrite (P0K_real m0 l Hm HNl HLl); lia).
  rewrite Z.pow_add_r, Z.pow_add_r in ELP by lia. change (4 ^ 4) with 256 in ELP.
  assert (EQ : Q = P4 * P4) by exact (Q_P4 m0 l Hm HNl HLl).
  assert (M : 0 <= P4 * (76 + 160 * a)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M2 : 0 <= P4 * (828 + 1440 * a)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (EG : gapZ p c K kap gA gB (Z.to_N (Fb1I m0 l Fb hs)) 0 = Fb1I m0 l Fb hs - EvEK p (xqN kap 0) - 6 * Z.of_nat p - 20).
  { change (gapZ p c K kap gA gB (Z.to_N (Fb1I m0 l Fb hs)) 0) with (gK p K (xqN kap 0) (Z.to_N (Fb1I m0 l Fb hs))).
    rewrite (gK_val m0 l Hm HNl HLl), Z2N.id; [reflexivity|].
    assert (0 <= Z.of_N (sumN hs)) by lia. assert (0 <= Z.of_N Fb) by lia.
    set (qq := Q) in *. set (pp := P4) in *. clearbody qq pp. lia. }
  unfold gDeath. rewrite EG.
  assert (0 <= Z.of_N (sumN hs)) by lia. assert (0 <= Z.of_N Fb) by lia.
  set (F1 := Fb1I m0 l Fb hs) in *. set (e1 := EvEK p (xqN kap 0)) in *. set (e0 := EvEK p x0) in *.
  set (kd := lin3d27_death.Kd (P0K kap)) in *. set (uo := lin3d25_comp.Uout (P0K kap)) in *. set (lp0 := Z.of_N (LpN (P0K kap))) in *.
  set (qq := Q) in *. set (pp := P4) in *. set (w := P4 * (828 + 1440 * a)) in *. set (u := P4 * (76 + 160 * a)) in *.
  set (ss := Z.of_N (sumN hs)) in *. set (ff := Z.of_N Fb) in *.
  clearbody F1 e1 e0 kd uo lp0 qq w u ss ff.
  assert (HH : pp * pp = qq) by (subst qq; reflexivity). clearbody pp.
  exists (Z.to_nat (F1 - e1 - 6 * Z.of_nat p - 20) - 4)%nat. repeat split; lia.
Qed.
Theorem irrL_death_odd Fb q (g : N) rr :
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr -> Nat.odd m0 = true ->
  exists gd : nat, Z.of_nat gd = gDeath m0 l Fb (dtsN q) /\
  lin3e23_end.Start p KAc G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr (resN (LOd m0 l (Z.to_N (Fb1I m0 l Fb (dtsN q)))) (map (lin3e78_old.chk kap) (seq 1 (lin3e63_step.kOf l - 1))))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K kap) 2)) (repeat Tp 7)
    (lin3d31_death.DdE *> [S0]^^gd *> fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)).
Proof using Hm HR HNA2 HSB HW.
  intros HF4 Hmod Hq HI Hcost HF Ho. destruct (irrL_run Fb q g rr HF4 Hmod Hq HI Hcost HF) as [R1 HG].
  destruct (irrL_room Fb (dtsN q) (absI_big m0 l Hm HR Fb q Hq HI)) as (G & EG & Hroom & Eg & _).
  assert (HFz : lin3e25_body.Fin (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)))
    by (apply Fin_fzB, (lin3e25_body.Fin_app [S1]), lin3e25_body.Fin_pow, HF).
  destruct (death_irr_odd m0 l Hm HR jw0 j0 HW _ _ G HFz HG EG Hroom Ho) as (gd & Egd & R2).
  exists gd. split; [lia|]. exact (progress_trans _ _ _ _ R1 R2).
Qed.
Theorem irrL_death_even Fb q (g : N) rr :
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr -> (2 <= m0)%nat -> Nat.even m0 = true ->
  exists gd : nat, Z.of_nat gd = gDeath m0 l Fb (dtsN q) /\
  lin3e23_end.Start p KAc G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr (resN (LE l (FbQ p c K kap gA gB 0 (Z.to_N (Fb1I m0 l Fb (dtsN q))) (lin3e63_step.kOf l))) (map (lin3e78_old.chk kap) (seq 1 (lin3e63_step.kOf l))))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K kap) 2)) (repeat Tp 7)
    (lin3d31_death.DdE *> [S0]^^gd *> fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)).
Proof using Hm HR HNA2 HSB HW.
  intros HF4 Hmod Hq HI Hcost HF H2 He. destruct (irrL_run Fb q g rr HF4 Hmod Hq HI Hcost HF) as [R1 HG].
  destruct (irrL_room Fb (dtsN q) (absI_big m0 l Hm HR Fb q Hq HI)) as (G & EG & Hroom & Eg & _).
  assert (HFz : lin3e25_body.Fin (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)))
    by (apply Fin_fzB, (lin3e25_body.Fin_app [S1]), lin3e25_body.Fin_pow, HF).
  destruct (death_irr_even m0 l Hm HR jw0 j0 HW _ _ G HFz HG EG Hroom H2 He) as (gd & Egd & R2).
  exists gd. split; [lia|]. exact (progress_trans _ _ _ _ R1 R2).
Qed.
End IrrL.
Section SeqL.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation kap := (S n + 2)%nat.
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (KfL (lp (seqL n))) (S n + 2))).
Local Notation x0 := (lin3e23_end.x0N (S n + 2)).
Theorem irrL_seq_odd Fb q (g : N) rr : Nat.even n = true ->
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + 16 ^ Z.of_nat p <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr ->
  exists gd : nat, Z.of_nat gd = gDeath (S n) l Fb (dtsN q) /\
  lin3e23_end.Start p (map N.to_nat (lTkA l)) G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr (resN (LOd (S n) l (Z.to_N (Fb1I (S n) l Fb (dtsN q)))) (map (lin3e78_old.chk kap) (seq 1 (lin3e63_step.kOf l - 1))))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K kap) 2)) (repeat Tp 7)
    (lin3d31_death.DdE *> [S0]^^gd *> fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)).
Proof.
  intros He HF4 Hmod Hq HI Hcost HF.
  assert (Ho : Nat.odd (S n) = true) by (rewrite Nat.odd_succ; exact He).
  exact (irrL_death_odd (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) (gsb_seq n) (jwN n) _ (winsN_eq n _ (wins_all n))
           Fb q g rr HF4 Hmod Hq HI Hcost HF Ho).
Qed.
Theorem irrL_seq_even Fb q (g : N) rr : Nat.odd n = true ->
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + 16 ^ Z.of_nat p <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr ->
  exists gd : nat, Z.of_nat gd = gDeath (S n) l Fb (dtsN q) /\
  lin3e23_end.Start p (map N.to_nat (lTkA l)) G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr (resN (LE l (FbQ p (lc l) (KfL p) kap (lgA l) (lgB l) 0 (Z.to_N (Fb1I (S n) l Fb (dtsN q))) (lin3e63_step.kOf l))) (map (lin3e78_old.chk kap) (seq 1 (lin3e63_step.kOf l))))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K kap) 2)) (repeat Tp 7)
    (lin3d31_death.DdE *> [S0]^^gd *> fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)).
Proof.
  intros Ho HF4 Hmod Hq HI Hcost HF.
  assert (He : Nat.even (S n) = true) by (rewrite Nat.even_succ; exact Ho).
  assert (H2 : (2 <= S n)%nat) by (destruct n; [discriminate | lia]).
  exact (irrL_death_even (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) (gsb_seq n) (jwN n) _ (winsN_eq n _ (wins_all n))
           Fb q g rr HF4 Hmod Hq HI Hcost HF H2 He).
Qed.
End SeqL.
