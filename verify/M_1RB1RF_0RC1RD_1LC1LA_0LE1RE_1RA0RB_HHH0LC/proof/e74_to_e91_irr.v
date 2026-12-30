(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb d27_to_d36_late e0_to_e0_fastphi e15_to_e17_bval
 e17_to_e54_endl e22_to_e57_ev e25_to_e67_next e56_to_e71_step e63_to_e72_lev e74_to_e76_ev r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e74_ctr.
Import lin3e23_seq lin3e56_memo lin3e63_step lin3e65_lock lin3e67_step lin3e67_lock lin3e69_stop lin3e71_step lin3e74_cyc.
Section Ctr.
Variables (m0 : nat) (l : Lv).
Local Notation k := (kOf l).
(* The counter has made at least one step at a stop. Only its last
   index determines the gap there. The initial gap stays on the right. *)
Definition finalFb := Z.to_N (FbZ (lp l) (lc l) (KfL (lp l)) (m0+2) (lgA l) (lgB l) (Nat.pred k)).
Lemma HNl : RealL m0 l -> NumL l. Proof. intros (_ & H & _). exact H. Qed.
Lemma HLl : RealL m0 l -> LockedL m0 l. Proof. intros (_ & _ & H & _). exact H. Qed.
Lemma FbK_val : (1 <= m0)%nat -> RealL m0 l ->
  Z.of_N finalFb = visitFb m0 l k /\ (4100 <= finalFb)%N.
Proof.
  intros Hm (_ & HN & HL & _). pose proof (kOf_ge2 m0 l Hm HN HL).
  destruct (visit_room m0 l Hm HN HL k ltac:(lia)) as (_ & _ & Pos).
  unfold finalFb. rewrite (FbZ_val m0 l Hm HN HL (Nat.pred k) ltac:(lia)), (Skk m0 l Hm HN HL). lia.
Qed.
End Ctr.
End lin3e74_ctr.

Module lin3e74_c0.
Import lin3r_rules lin3r_round lin3d24_leftend lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e29_chain lin3e56_memo lin3e65_const lin3e65_lock lin3e69_lci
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
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation x0 := (lin3e23_end.x0N (m0 + 2)).
Local Notation HNl := (HNl m0 l HR).
Local Notation HLl := (HLl m0 l HR).
Lemma x0_val : Z.of_N x0 = 76 + 160 * a.
Proof. pose proof (xs15 m0 l Hm HNl HLl 0) as E. change (16 ^ Z.of_nat 0) with 1 in E. unfold lin3e23_end.x0N. lia. Qed.
Lemma EV0_15 : 15 * EvEK p x0 = 4096 * Q - 480 * (P4 * (76 + 160 * a)) - 76.
Proof. rewrite <- x0_val. exact (visit_price m0 l Hm HNl HLl 0). Qed.
Lemma G0_val : lin3e23_end.G0Z p K kap = 6 * L - 298 * a - 122.
Proof.
  destruct (EvF_lv m0 l Hm HNl HLl) as [EE _]. pose proof (lev_L4 m0 l Hm HNl HLl) as L4.
  unfold lin3e23_end.G0Z. rewrite EE, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z, x0_val.
  change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. lia.
Qed.
Definition Good0 (Fb : N) : Prop := (4100 <= Fb)%N /\ EvEK p x0 + 6 * Z.of_nat p + 20 <= Z.of_N Fb.
Lemma a_small : 1024 * (3 * a + 1) <= 3 * L + 1 /\ 5 <= a.
Proof. exact (base_room m0 l Hm HNl HLl). Qed.
Lemma EV0_bd : 240 * Q <= EvEK p x0 /\ EvEK p x0 - EvEK p (xqN kap 0) = 32 * (P4 * (828 + 1440 * a)).
Proof.
  split.
  - pose proof EV0_15. destruct a_small. pose proof (P4_L m0 l Hm HNl HLl).
    pose proof (Q_big m0 l Hm HNl HLl). pose proof (Q_P4 m0 l Hm HNl HLl).
    assert (P4 * (76 + 160 * a) <= P4 * P4) by (apply Z.mul_le_mono_nonneg_l; lia). lia.
  - pose proof (visit_drop m0 l Hm HNl HLl 0) as D.
    change (16 ^ Z.of_nat 0) with 1 in D. rewrite Z.mul_1_r, (Z.add_comm _ 828) in D. exact D.
Qed.
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp l) (KfL (lp l)) (m0 + 2))).
Local Notation n0 := (lin3e23_end.n0Z (lp l) (KfL (lp l)) (m0 + 2)).
Local Notation Fb1 := (lin3e23_end.Fb1Z (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l)).
Lemma c0_prem : (x0 < 2 * 4 ^ N.of_nat (S p))%N /\ (6 <= G0)%N /\
  lin3e15_psi.Ev (wFresh (S p)) - Z.of_N (G0 - 2) = Z.of_N (x0 + 2 * 4 ^ N.of_nat (S p)).
Proof.
  destruct a_small. pose proof x0_val. pose proof G0_val. pose proof (lev_L4 m0 l Hm HNl HLl).
  destruct HNl as (Hp & _). destruct (kOK_ok p K (kOK_KfL p Hp)) as (EE & _).
  assert (E4 : Z.of_N (4 ^ N.of_nat (S p)) = 4 ^ Z.of_nat (S p)) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  split; [lia|]. split; [lia|]. rewrite EE. unfold lin3e23_end.G0Z in *. lia.
Qed.
Lemma n0_val : n0 = visitV m0 l 0 + 8 * L - Z.of_N x0 + 8.
Proof.
  destruct a_small. pose proof (lev_pa m0 l Hm HNl HLl). pose proof x0_val.
  unfold lin3e23_end.n0Z, visitV. change (visitX m0 0) with x0.
  rewrite (aK_val m0 l Hm HNl HLl), G0_val, Z2N.id by lia. lia.
Qed.
Lemma Fb1_val : Fb1 = visitFb m0 l 0.
Proof.
  destruct (levC m0 l Hm HNl HLl) as (_ & EUB & ECA & _ & _ & _ & EKd & EWA & _).
  destruct (z_closed m0 l Hm HNl HLl 0) as [A0 _]. change (16 ^ Z.of_nat 0) with 1 in A0.
  destruct HLl as (_ & EgB & _). unfold gBk in EgB. pose proof (lev_pa m0 l Hm HNl HLl).
  unfold lin3e23_end.Fb1Z, lin3e23_end.y0Z, lin3e23_end.dBZ, visitFb.
  change (visitX m0 0) with x0. rewrite n0_val, x0_val. lia.
Qed.
(* Additional cells in the first return all go into its outgoing gap. *)
Theorem start_extra Fb R X B : Z.of_N (lgSB l) <= Q -> Fb1 <= B -> Fin X ->
  lin3e23_end.Start p KAc G0 Fb R -[tm]->+
  lin3w_wipe.CHr 0inf (KAc ++ KA) (repeat Tp (Z.to_nat (n0 + 1 + B - Fb1))) X ->
  lin3e23_end.Start p KAc G0 Fb R -[tm]->+ SA p KAc gAn gBn 0 (Z.to_N B) X.
Proof.
  intros HSB HB HX W.
  destruct (visit_room m0 l Hm HNl HLl 0 ltac:(lia)) as (_ & N & F).
  change (visitX m0 0) with x0 in N. rewrite <- n0_val in N. rewrite <- Fb1_val in F.
  destruct (levC m0 l Hm HNl HLl) as (_ & _ & ECA & _ & _ & _ & _ & EWA & EWB).
  destruct (z_closed m0 l Hm HNl HLl 0) as [A0 _]. change (16 ^ Z.of_nat 0) with 1 in A0.
  destruct HLl as (_ & EgB & _). unfold gBk in EgB. pose proof (lev_pa m0 l Hm HNl HLl).
  pose proof (lev_L4 m0 l Hm HNl HLl). destruct a_small.
  destruct HR as ((HKA & HKB & MA & _ & MB) & (Hp & HgA & HgB & HC) & _).
  destruct (cstOK_ok p c Hp HC) as (_ & EUB & _ & _ & _ & _ & EKd).
  pose proof (mA0_eq p c gA gB Hp HgA HgB HC ltac:(lia)) as M.
  pose proof (lin3d32_climb.six_Lp p) as E6. fold (gd p) in E6. fold (gdZ p) in E6.
  set (r := Z.to_nat (n0 + B - Fb1)).
  replace (Z.to_nat (n0 + 1 + B - Fb1)) with (S r) in W by (unfold r; lia).
  pose proof (cycle0_gen p Hp _ _ gAn gBn (Z.to_nat (lNA l)) HKA HKB (N.to_nat (lgSB l))
    r G0 Fb _ X HX MA (MB _ (le_n _)) W ltac:(unfold r; lia) ltac:(unfold gdZ in E6; lia)) as C.
  rewrite EUB, EKd in C.
  pose proof (Q_big m0 l Hm HNl HLl). pose proof (P4_L m0 l Hm HNl HLl).
  assert (E : Z.of_nat (r - (S (mA p gAn gBn 0) - gBn)) - cUB c - cKd c = B).
  { unfold r, lin3e23_end.Fb1Z, lin3e23_end.y0Z, lin3e23_end.dBZ in *. lia. }
  rewrite E in C. apply C. lia.
Qed.
Theorem start_SA jw j0 Fb0 R : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Z.of_N (lgSB l) <= Q -> Fin R -> Good0 Fb0 ->
  lin3e23_end.Start p KAc G0 Fb0 R -[tm]->+
  SA p KAc gAn gBn 0 (Z.to_N Fb1) (lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gK p K x0 Fb0)) *> R).
Proof.
  intros HW HSB HF [H4 HG]. pose proof (lev_pa m0 l Hm HNl HLl). pose proof (lev_am m0 l Hm HNl HLl).
  destruct HNl as (Hp & _). destruct (kOK_ok p K (kOK_KfL p Hp)) as (_ & Ea & Eg).
  destruct c0_prem as (_ & HG6 & ET).
  assert (Fr : FreshRun p x0 G0 Fb0).
  { apply (counter_all p _ _ _ _ HW ltac:(lia) ltac:(lia) 0 ltac:(lia) G0 Fb0 HG6 H4 ET).
    fold x0. rewrite Eg, (gK_val m0 l Hm HNl HLl). lia. }
  apply start_extra; [exact HSB|lia|apply Fin_app, Fin_pow, HF|].
  destruct (Fr 0inf (KAc ++ KA) R) as (rho & nE & A & W). rewrite Ea in A. rewrite Eg in W.
  replace (Z.to_nat (n0 + 1 + Fb1 - Fb1)) with (S (3 + (3 * rho + nE))) by (unfold lin3e23_end.n0Z; lia). exact W.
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
