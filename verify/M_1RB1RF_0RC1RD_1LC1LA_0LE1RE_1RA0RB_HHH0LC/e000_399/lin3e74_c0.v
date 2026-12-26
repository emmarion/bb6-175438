From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e23_end lin3m2_ahalf.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e29_chain lin3e56_memo lin3e65_const lin3e65_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e69_stop.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e22_stop lin3e71_step lin3e74_cyc lin3e74_ctr.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  destruct a_small as [AS A5]. pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_P4 m0 l Hm HNl HLl) as QP.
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
  destruct HLl as (_ & EgB & _). pose proof a_small as [AS A5]. pose proof (lev_pa m0 l Hm HNl HLl) as Pa.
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
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  unfold lin3e23_end.c0B, lin3e23_end.y0Z, lin3e23_end.n0Z, lin3e23_end.dBZ, gdZ.
  rewrite (aK_val m0 l Hm HNl HLl), (gK_val m0 l Hm HNl HLl), G0_val, Z2N.id by lia. rewrite EUB, ECA, EKd, EWA, EWB in *. rewrite <- L4. unfold gBk in EgB.
  set (e0 := EvEK p x0) in *. set (qq := Q) in *. set (pp := P4) in *. set (za := zAi 0) in *. set (na := lNA l) in *. set (gb := gB) in *.
  clearbody e0 qq pp za na gb.
  repeat (apply andb_true_intro; split); first [apply Z.leb_le | apply N.leb_le]; lia.
Qed.
Lemma good0_1 : Good m0 l 0 (Z.to_N (lin3e23_end.Fb1Z p c K kap gA gB)).
Proof.
  unfold Good. cbv beta. rewrite Fb1_val. destruct EV0_bd as [EB ED].
  pose proof a_small as [AS A5]. pose proof (lev_pa m0 l Hm HNl HLl) as Pa.
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_big m0 l Hm HNl HLl) as QG.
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
