(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb d27_to_d36_late e0_to_e0_fastphi e15_to_e17_bval
 e17_to_e54_endl e22_to_e57_ev e25_to_e67_next e56_to_e71_step e63_to_e72_lev e74_to_e76_ev r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e74_ctr.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d24_leftend lin3d25_train lin3d26_debris lin3d28_dd lin3d44_partial lin3e22_chk lin3e23_body
 lin3e23_seq lin3e25_body lin3e56_memo lin3e63_step lin3e65_const lin3e65_lock lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e22_stop
 lin3e71_step lin3e74_cyc.
#[local] Set Default Proof Using "All".
Section Ctr.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation zAi := (zA (lp l) (lc l) (lgA l) (lgB l)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Variable k0 : nat.
Hypothesis Hk0 : (k0 < kOf l)%nat.
Local Notation FbK Fb0 := (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) k0 Fb0 (kOf l - k0)).
Local Notation RSK Fb0 R0 := (RS (lp l) (Z.to_nat (lgA l)) (Z.to_nat (lgB l)) (xqN (m0 + 2)) k0 Fb0 R0 (kOf l - k0)).
Lemma HNl : NumL l. Proof using HR. exact (proj1 (proj2 HR)). Qed.
Lemma HLl : LockedL m0 l. Proof using HR. exact (proj1 (proj2 (proj2 HR))). Qed.
Theorem counter_real jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l k0 Fb0 ->
  SA p KAc gAn gBn k0 Fb0 R0 -[tm]->* SA p KAc gAn gBn k (FbK Fb0) (RSK Fb0 R0).
Proof.
  intros HW HF HG. destruct HR as ((HKA & HKB & MA & MB & _) & HN & HL & HNA). destruct HN as (Hp & HgA & HgB & HC).
  pose proof (k_le m0 l Hm HNl HLl) as KL.
  pose proof (counter_okF p c K kap gA gB (lNA l) 0 Hp HgA HgB HC (kOK_KfL p Hp) KAc KBc (m0 + 5)%nat jw j0 k0 (k - k0)%nat Fb0 R0 HF HKA HKB MA
           (MB (Z.to_nat 0)) HW ltac:(lia) ltac:(lia) ltac:(lia) (body_from m0 l Hm HNl HLl HNA k0 (k - k0) Fb0 ltac:(lia) HG)) as X.
  replace (k0 + (k - k0))%nat with k in X by lia. exact X.
Qed.
Definition StopSt (Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (lin3t_round.tc lin3t_round.t1 *> [S0]^^(Z.to_nat (24 * L + zAi k)) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Theorem stop_real jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l k0 Fb0 ->
  SA p KAc gAn gBn k0 Fb0 R0 -[tm]->* StopSt (FbK Fb0) (RSK Fb0 R0).
Proof.
  intros HW HF HG. eapply evstep_trans; [exact (counter_real jw j0 Fb0 R0 HW HF HG)|].
  destruct HNl as (Hp & HgA & HgB & HC). destruct (levC m0 l Hm HNl HLl) as (EUA & _).
  unfold StopSt. rewrite <- EUA.
  exact (lin3e23_end.stop_ok p c gA gB KAc k _ _ Hp HgA HgB HC (kStop_affL _ _ _ _)).
Qed.
Lemma FbK_val Fb0 : Z.of_N (FbK Fb0) = EvEK p (xqN kap kk) - 24 * L - 12 * zAi kk - 1976 * a - 588 /\ (4100 <= FbK Fb0)%N.
Proof.
  assert (Hk : (kk < k)%nat) by lia.
  pose proof (FbZ_val m0 l Hm HNl HLl kk Hk) as EF. destruct (good_S m0 l Hm HNl HLl kk Hk) as [G1 G2].
  assert (EQ : FbK Fb0 = Z.to_N (FbZ p c K kap gA gB kk)).
  { replace (k - k0)%nat with (S (kk - k0)) by lia. cbn [FbQ]. replace (k0 + (kk - k0))%nat with kk by lia. reflexivity. }
  rewrite EQ. split; [|exact G1]. rewrite Z2N.id; [exact EF|]. lia.
Qed.
End Ctr.
End lin3e74_ctr.

Module lin3e74_c0.
Import lin3r_rules lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e29_chain lin3e56_memo lin3e65_const lin3e65_lock lin3e69_lci
 lin3e69_easy lin3e69_seq lin3e69_stop lin3e22_stop lin3e71_step lin3e74_cyc lin3e74_ctr.
#[local] Set Default Proof Using "All".
Section C0.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Hypothesis HNA2 : lNA l <= WB (lp l) - 2.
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
Local Notation zAi := (zA (lp l) (lc l) (lgA l) (lgB l)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation x0 := (lin3e23_end.x0N (m0 + 2)).
Local Notation HNl := (HNl m0 l HR).
Local Notation HLl := (HLl m0 l HR).
Lemma x0_val : Z.of_N x0 = 76 + 160 * a.
Proof. pose proof (xs15 m0 l Hm HNl HLl 0) as E. change (16 ^ Z.of_nat 0) with 1 in E. unfold lin3e23_end.x0N. lia. Qed.
Lemma EV0_15 : 15 * EvEK p x0 = 4096 * Q - 480 * (P4 * (76 + 160 * a)) - 76.
Proof.
  change (EvEK p x0) with (EvEOf p x0). rewrite EvEOf_15, N2Z.inj_add, N2Z.inj_mul, lin3e29_chain.p4_Z, x0_val.
  change (Z.of_N 2) with 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite (Q_P4 m0 l Hm HNl HLl). ring.
Qed.
Lemma G0_val : lin3e23_end.G0Z p K kap = 6 * L - 298 * a - 122.
Proof.
  destruct (EvF_lv m0 l Hm HNl HLl) as [EE _]. pose proof (lev_L4 m0 l Hm HNl HLl) as L4.
  unfold lin3e23_end.G0Z. rewrite EE, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z, x0_val.
  change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. lia.
Qed.
Definition Good0 (Fb : N) : Prop := (4100 <= Fb)%N /\ EvEK p x0 + 6 * Z.of_nat p + 20 <= Z.of_N Fb.
Lemma a_small : 1024 * (3 * a + 1) <= 3 * L + 1 /\ 5 <= a.
Proof.
  pose proof (kOf_ge2 m0 l Hm HNl HLl) as K2. pose proof (pb m0 l Hm HNl HLl 0 ltac:(lia)) as PB.
  change (16 ^ Z.of_nat 0) with 1 in PB. pose proof (lev_am m0 l Hm HNl HLl). lia.
Qed.
Lemma EV0_bd : 240 * Q <= EvEK p x0 /\ EvEK p x0 - EvEK p (xqN kap 0) = 32 * (P4 * (828 + 1440 * a)).
Proof.
  pose proof EV0_15 as E0. pose proof (EV15 m0 l Hm HNl HLl 0) as E1. pose proof (xz15 m0 l Hm HNl HLl 0) as X1.
  change (16 ^ Z.of_nat 0) with 1 in X1. cbv beta in E1.
  destruct a_small as [AS A5]. pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (Q_P4 m0 l Hm HNl HLl) as QP.
  assert (EX : xZ p c K gA gB 0 = 904 + 1600 * a) by lia. rewrite EX in E1.
  assert (M : 0 <= P4 * (76 + 160 * a) /\ P4 * (76 + 160 * a) <= P4 * P4) by (split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg_l; lia]).
  replace (P4 * (904 + 1600 * a)) with (P4 * (76 + 160 * a) + P4 * (828 + 1440 * a)) in E1 by ring.
  rewrite <- QP in M.
  set (u := P4 * (76 + 160 * a)) in *. set (w := P4 * (828 + 1440 * a)) in *. set (qq := Q) in *.
  set (e0 := EvEK p x0) in *. set (e1 := EvEK p (xqN kap 0)) in *. assert (1000000 <= qq) by (pose proof (Q_big m0 l Hm HNl HLl); unfold qq; lia).
  clearbody u w qq e0 e1. lia.
Qed.
Lemma Fb1_val : lin3e23_end.Fb1Z p c K kap gA gB = EvEK p x0 - 24 * L + 15 * Z.of_nat p - 530 * a - 60.
Proof.
  destruct (levC m0 l Hm HNl HLl) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct (z_closed m0 l Hm HNl HLl 0) as [A0 _]. change (16 ^ Z.of_nat 0) with 1 in A0.
  destruct HLl as (_ & EgB & _). pose proof a_small as [AS A5].
  unfold lin3e23_end.Fb1Z, lin3e23_end.y0Z, lin3e23_end.n0Z, lin3e23_end.dBZ.
  rewrite (aK_val m0 l Hm HNl HLl), G0_val, Z2N.id by lia. rewrite EUB, ECA, EKd, EWA. unfold gBk in EgB. lia.
Qed.
Theorem c0_real NB0 Fb0 : NB0 <= Q -> Good0 Fb0 -> lin3e23_end.c0B p c K kap gA gB (lNA l) NB0 Fb0 = true.
Proof.
  intros HNB [HF1 HF2].
  destruct (levC m0 l Hm HNl HLl) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct (z_closed m0 l Hm HNl HLl 0) as [A0 _]. change (16 ^ Z.of_nat 0) with 1 in A0.
  destruct HLl as (_ & EgB & _). pose proof a_small as [AS A5]. pose proof (lev_pa m0 l Hm HNl HLl) as Pa.
  pose proof (lev_L4 m0 l Hm HNl HLl) as L4. destruct EV0_bd as [EB _].
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  unfold lin3e23_end.c0B, lin3e23_end.y0Z, lin3e23_end.n0Z, lin3e23_end.dBZ, gdZ.
  rewrite (aK_val m0 l Hm HNl HLl), (gK_val m0 l Hm HNl HLl), G0_val, Z2N.id by lia. rewrite EUB, ECA, EKd, EWA, EWB in *. rewrite <- L4. unfold gBk in EgB.
  set (e0 := EvEK p x0) in *. set (qq := Q) in *. set (pp := P4) in *. set (za := zAi 0) in *. set (na := lNA l) in *. set (gb := gB) in *.
  clearbody e0 qq pp za na gb.
  repeat (apply andb_true_intro; split); first [apply Z.leb_le | apply N.leb_le]; lia.
Qed.
Lemma good0_1 : Good m0 l 0 (Z.to_N (lin3e23_end.Fb1Z p c K kap gA gB)).
Proof.
  unfold Good. cbv beta. rewrite Fb1_val. destruct EV0_bd as [EB ED].
  pose proof a_small as [AS A5].
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  assert (M : P4 * 828 <= P4 * (828 + 1440 * a)) by (apply Z.mul_le_mono_nonneg_l; lia).
  set (w := P4 * (828 + 1440 * a)) in *. set (e0 := EvEK p x0) in *. set (e1 := EvEK p (xqN kap 0)) in *. set (qq := Q) in *. set (pp := P4) in *.
  clearbody w e0 e1 qq pp. split; [|rewrite Z2N.id]; lia.
Qed.
Theorem start_SA jw j0 Fb0 R : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Z.of_N (lgSB l) <= Q -> Fin R -> Good0 Fb0 ->
  lin3e23_end.Start p KAc (Z.to_N (lin3e23_end.G0Z p K kap)) Fb0 R -[tm]->+
  SA p KAc gAn gBn 0 (Z.to_N (lin3e23_end.Fb1Z p c K kap gA gB)) (lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gK p K x0 Fb0)) *> R).
Proof.
  intros HW HSB HF HG. pose proof (lev_pa m0 l Hm HNl HLl) as Pa. pose proof (lev_am m0 l Hm HNl HLl) as Am.
  destruct HR as ((HKA & HKB & MA & _ & MB0) & HN & HL & HNA). destruct HN as (Hp & HgA & HgB & HC).
  refine (lin3e25_body.start_okF p c K kap gA gB (lNA l) Hp HgA HgB HC (kOK_KfL p Hp) (Z.of_N (lgSB l)) KAc KBc (m0 + 5)%nat jw j0 Fb0 R HF HKA HKB MA
           (MB0 _ _) HW ltac:(lia) ltac:(lia) (c0_real _ Fb0 HSB HG)). lia.
Qed.
Lemma Fin_R1 Fb0 R : Fin R -> Fin (lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gK p K x0 Fb0)) *> R).
Proof. intro HF. apply Fin_app, Fin_pow, HF. Qed.
End C0.
End lin3e74_c0.

Module lin3e91_irr.
Import lin3b1_jump lin3d25_comp lin3d27_death lin3e65_const lin3e69_lci lin3e35_kap lin3e22_chk lin3e22_stop lin3e23_seq lin3e23_end lin3e56_memo lin3e71_step
 lin3e48_abse lin3e17_val.
Lemma absI_aff hs : forall I, absI I hs = 4 ^ Z.of_nat (length hs) * I + absI 0 hs.
Proof.
  induction hs as [|h hs IH]; intro I; [cbn [absI length]; change (4 ^ Z.of_nat 0) with 1; lia|].
  cbn [absI length]. rewrite (IH (4 * I + 4 - Z.of_N h)), (IH (4 * 0 + 4 - Z.of_N h)).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.
Lemma absI_dts q : 15 * absI 0 (dtsN q) = 30 * (4 ^ Z.of_nat q - 1) - 8 * (16 ^ Z.of_nat q - 1).
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [dtsN absI]. rewrite absI_aff, dtsN_length, lin3e0_fastphi.LpF_eq.
  pose proof (lin3e17_law.LpN_Z q) as EL. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia.
  rewrite N2Z.inj_mul. change (Z.of_N 6) with 6.
  assert (E16 : 16 ^ Z.of_nat q = 4 ^ Z.of_nat q * 4 ^ Z.of_nat q).
  { rewrite <- Z.pow_mul_l. reflexivity. }
  set (u := 4 ^ Z.of_nat q) in *. set (w := 16 ^ Z.of_nat q) in *. set (A := absI 0 (dtsN q)) in *. set (LL := Z.of_N (LpN q)) in *.
  clearbody u w A LL. nia.
Qed.
Section Irr.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Hypothesis HNA2 : lNA l <= WB (lp l) - 2.
Hypothesis HSB : Z.of_N (lgSB l) <= 16 ^ Z.of_nat (lp l).
Variables (jw0 j0 : nat).
Hypothesis HW : winsB (lp l) (m0 + 5) jw0 (m0 + 2) j0 = true.
Local Notation p := (lp l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation x0 := (lin3e23_end.x0N (m0 + 2)).
Definition Fb1I (Fb : N) (hs : list N) : Z :=
  16 * absI (EvEK p x0 - Z.of_N (Fb - 4)) hs + Z.of_N Fb + Z.of_N (sumN hs) + 2 * Z.of_nat (length hs)
  - 24 * L + 15 * Z.of_nat p - 530 * a - 43.
Definition gDeath (Fb : N) (hs : list N) : Z :=
  Fb1I Fb hs - EvEK p (xqN kap 0) - 6 * Z.of_nat p - 24 - lin3d25_comp.Uout (P0K kap) - lin3d27_death.Kd (P0K kap).
Lemma absI_big Fb q : (4 <= q)%nat -> Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  80 * Q <= absI (EvEK p x0 - Z.of_N (Fb - 4)) (dtsN q).
Proof using Hm HR.
  clear HSB HNA2 HW. intros Hq HI. rewrite absI_aff, dtsN_length. pose proof (absI_dts q) as E.
  assert (E16 : 16 ^ Z.of_nat q = 4 ^ Z.of_nat q * 4 ^ Z.of_nat q) by (rewrite <- Z.pow_mul_l; reflexivity).
  assert (H4 : 256 <= 4 ^ Z.of_nat q) by (change 256 with (4 ^ 4); apply Z.pow_le_mono_r; lia).
  set (u := 4 ^ Z.of_nat q) in *. set (w := 16 ^ Z.of_nat q) in *. set (A := absI 0 (dtsN q)) in *.
  set (I0 := EvEK p x0 - Z.of_N (Fb - 4)) in *. set (qq := Q) in *.
  assert (HI0 : u + qq <= I0) by (unfold I0; lia).
  assert (0 <= qq) by lia.
  clearbody u w A I0 qq. subst w. pose proof (Z.mul_le_mono_nonneg_l _ _ u ltac:(lia) HI0). pose proof (Z.mul_le_mono_nonneg_r _ _ qq ltac:(lia) H4). lia.
Qed.
End Irr.
End lin3e91_irr.
