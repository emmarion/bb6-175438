From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e16_chk lin3e17_law lin3e23_end lin3e68_cert lin3s2_train.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3c3_marker lin3d16_seeds lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d38_level0 lin3e16_child lin3e23_body lin3e23_seq lin3e25_body lin3e56_memo lin3e57_fun lin3e63_step lin3e65_tail lin3e65_use lin3e65_const lin3e65_tp lin3e65_lock lin3e67_pre lin3e67_next lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e69_stop lin3e69_size.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e69_step lin3e71_cert lin3e71_step lin3e70_next lin3e84_gen.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma LN_S q : LN_ (S q) = 4 * LN_ q + 1.
Proof.
  pose proof (lin3e17_law.LpN_Z q) as E1. pose proof (lin3e17_law.LpN_Z (S q)) as E2. fold (LN_ q) in E1. fold (LN_ (S q)) in E2.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia. lia.
Qed.
Lemma pw2_LN q : lin3s2_train.pw2 q = 6 * LN_ q + 2.
Proof.
  unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. pose proof (lin3e17_law.LpN_Z q) as E. fold (LN_ q) in E.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E by lia.
  replace (Z.of_nat (2 * q + 3)) with (2 * Z.of_nat q + 3) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2 ^ 2) with 4. change (2 ^ 3) with 8. lia.
Qed.
Lemma Lp_LN q : Z.of_nat (Lp q) = LN_ q.
Proof. unfold LN_. rewrite (LpN_eq q). lia. Qed.
Section Lev.
Variables (m : nat) (l : Lv).
Hypothesis Hm : (1 <= m)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m l.
Local Notation p := (lp l).
Local Notation L := (LN_ (lp l)).
Lemma lev_Q : pk (S m) = S p. Proof. destruct HL as (E & _). lia. Qed.
Lemma lev_U : Uout (S p) = 24 * L /\ Uout p = 6 * L - 2 /\ Kd p = 2 * L - 3 * Z.of_nat p.
Proof.
  destruct HN as (Hp & _ & _ & HC). destruct (cstOK_ok p (lc l) Hp HC) as (EUA & EUB & _ & _ & _ & _ & EKd).
  destruct (levC m l Hm HN HL) as (A & B & _ & _ & _ & _ & D & _). lia.
Qed.
Lemma lev_gA : Z.of_nat (gAn' m) = 24 * L - 266 - 538 * aL m.
Proof.
  destruct lev_U as (EU & _). pose proof (lev_Lp m l Hm HN HL) as HLp. pose proof (lev_pa m l Hm HN HL) as Pa.
  unfold gAn'. rewrite lev_Q, EU. unfold zAk. lia.
Qed.
Lemma lev_Gs : Z.of_nat (tokB1 m - 2) <= Z.of_nat (gAn' m) + Z.of_nat (6 * Lp (pk (S m) - 1)) /\
  Z.of_nat (GsP m) = 6 * L - 298 * aL m - 122.
Proof.
  pose proof lev_gA as EG. pose proof (tokB1_val m) as ET. unfold tokB1Z in ET.
  rewrite <- lin3s2_train.pw2_eq, lev_Q, pw2_LN, LN_S in ET. fold (aL m) in ET.
  pose proof (lev_Lp m l Hm HN HL) as HLp. pose proof (lev_pa m l Hm HN HL) as Pa.
  assert (E6 : Z.of_nat (6 * Lp (pk (S m) - 1)) = 6 * L).
  { rewrite lev_Q. replace (S p - 1)%nat with p by lia. rewrite Nat2Z.inj_mul, Lp_LN. reflexivity. }
  assert (H2 : (2 <= tokB1 m)%nat) by (unfold tokB1; lia).
  unfold GsP. split; lia.
Qed.
End Lev.
#[local] Set Default Proof Using "All".
Section Odd.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation K := (KfL (lp l)).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation K1 := (K1n (lp l) (lgA l) (lgB l) (Nat.pred (kOf l)) (map N.to_nat (lTkA l))).
Local Notation l' := (nextO (S m0) l).
Local Notation p' := (4 * lp l + 10)%nat.
Lemma HNl : NumL l. Proof. destruct HR as (_ & H & _). exact H. Qed.
Lemma HLl : LockedL m0 l. Proof. destruct HR as (_ & _ & H & _). exact H. Qed.
Lemma real_next : RealL (S m0) l'. Proof. exact (stepO_inv m0 l Hm Ho HR). Qed.
Lemma Ekk : S kk = kOf l. Proof. pose proof (kOf_ge2 m0 l Hm HNl HLl). lia. Qed.
Lemma lock_odd : 15 * tAz l - tpF15 p c K gA gB kk 0 = 15 * eAz (S m0).
Proof.
  destruct HR as (HS & HN & HL & HNA).
  pose proof (tA_lb m0 l Hm HN HL) as HtA.
  assert (Htp : F * F + 6 <= tpz (S m0) l).
  { unfold tpz, eBz, eAz, aL. set (x := F * F) in *. clearbody x. lia. }
  destruct (pref_ok m0 l Hm HN HL Ho HNA _ Htp) as [P1 R1]. destruct (pref_ok m0 l Hm HN HL Ho HNA _ HtA) as [P2 R2].
  destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  assert (H4100 : (4100 <= Fb2L (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l) (Nat.pred (kOf l)))%N) by lia.
  pose proof (stopB_odd m0 l Hm HN HL _ Ho H4100) as S2.
  pose proof (Yg_val m0 l Hm HN HL) as EY.
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (certF2_real m0 l HL) as HC.
  assert (HB : oddC (S m0) (mkW (m0 + 5) (m0 + 5) (m0 + 6) (m0 + 5) (m0 + 5) (m0 + 6)
                      (lin3e68_cert.krw (Z.to_N (80 * aL m0 + 28)) (qW m0) (qW m0) (sW m0)) (jW m0) (jW m0) 0
                      (lin3e68_cert.r1W (2 * lp l + 4) (a1W m0)) (lin3e68_cert.k2w (a1W m0) 1)) l = true).
  { unfold oddC. cbn [wk0 wjw1 wjw wj0 wj1 wj2 wkr wk0c wj wh1 wr1 wk2].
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
    - exact (lvG m0 (lp l) Ep). }
  destruct HN as (Hp & HgA & HgB & HCs). destruct HL as (E & HL2).
  pose proof (lock_from_LCI m0 _ l (conj Hp (conj HgA (conj HgB HCs))) (conj E HL2) HB (LCI_all m0 l E HCs)) as HLk.
  unfold lockB in HLk. apply Z.eqb_eq in HLk. rewrite <- tpF15_f in HLk. exact HLk.
Qed.
Theorem preI_odd (t : Z) : F * F + 6 <= t ->
  PreI K1 (pk (S (S m0))) (Z.to_N (tAz l)) (Z.to_N t) (t - tAz l + eAz (S m0)).
Proof.
  intro Ht. destruct HR as (HS & HN & HL & HNA). destruct HS as (HKA & HKB & MA & MB & _).
  destruct (pref_ok m0 l Hm HN HL Ho HNA _ Ht) as [P1 R1].
  destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  assert (H4100 : (4100 <= Fb2L (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l) (Nat.pred (kOf l)))%N) by lia.
  pose proof (stopB_odd m0 l Hm HN HL _ Ho H4100) as S2.
  pose proof (Yg_val m0 l Hm HN HL) as EY.
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (certF2_real m0 l HL) as HC. rewrite <- EY in HC.
  pose proof (tA_lb m0 l Hm HN HL) as HtA.
  pose proof lock_odd as HLk.
  destruct HN as (Hp & HgA & HgB & HCs).
  pose proof (kOK_KfL p Hp) as HK.
  assert (Haff : affL p c (S kk) (gA - cUA c) (gB - cUB c) = true) by (rewrite Ekk; apply kStop_affL).
  assert (LN : 15 * (Z.of_N (Z.to_N (tAz l)) - 6) = N15 p c K gA gB kk).
  { rewrite (N15_f p c K gA gB kk Hp HK). pose proof (LN_all p c K gA gB kk) as H. apply Z.eqb_eq in H. unfold tAz.
    assert (0 <= N15f p c K gA gB kk / 15 + 6) by (pose proof HtA as H0; unfold tAz in H0; assert (0 <= F * F) by nia; lia).
    rewrite Z2N.id by assumption. exact H. }
  assert (Et : Z.of_N (Z.to_N t) = t) by (assert (0 <= F * F) by nia; lia).
  unfold roomZ in R1. apply andb_prop in R1 as [RB1 RB2]. apply Z.leb_le in RB1, RB2.
  rewrite lin3e16_chk.U16c_eq in RB1. change (Z.of_nat 4) with 4 in RB1.
  rewrite <- Et in RB1, RB2.
  intros G X HX.
  exact (child_t p c K gA gB (lNA l) 0 kk KAc KBc (S m0) Hp HgA HgB HCs HK Haff
           ltac:(pose proof (kOf_ge2 m0 l Hm (conj Hp (conj HgA (conj HgB HCs))) HL); lia)
           HKA HKB MA (MB O) (Qn_pk m0 p Ep) (m0 + 5)%nat (m0 + 5)%nat (m0 + 6)%nat (m0 + 5)%nat (m0 + 5)%nat (m0 + 6)%nat _ _ _ _ _ _
           0%N (Z.to_N (tAz l)) S2 (debB_lv p) ltac:(rewrite EY; unfold aL; lia) ltac:(lia) HC LN
           (Z.to_N t) (t - tAz l + eAz (S m0)) G X P1 ltac:(lia) RB2 ltac:(rewrite Et; lia) HX).
Qed.
Definition cFz : Z := tAz l + 8 * LN_ p' - 3 * Z.of_nat p' + 178 * aL (S m0) + 53.
Theorem pinch_odd (a : N) (G : nat) X : cFz <= Z.of_N a -> Fin X ->
  Barr0 (retS (map N.to_nat (skipn 2 (lTkA l'))) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  lin3e23_end.Start (lp l') (map N.to_nat (lTkA l')) (Z.to_N (6 * LN_ p' - 298 * aL (S m0) - 122)) (Z.to_N (Z.of_N a - cFz))
    (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. destruct real_next as (HS' & HN' & HL' & HNA').
  pose proof HR as (HS & HN & HL & HNA). pose proof HS as (HKA & HKB & MA & MB & _).
  pose proof (tA_lb m0 l Hm HN HL) as HtA. pose proof lock_odd as HLk.
  assert (HF0 : 0 <= F * F) by nia.
  assert (Hm' : (1 <= S m0)%nat) by lia.
  pose proof (lev_Q (S m0) l' ltac:(first [exact Hm' | exact HN' | exact HL']) ltac:(first [exact HL' | exact HN'])) as EQ. cbn [lp nextO] in EQ.
  destruct (lev_U (S m0) l' Hm' HN' HL') as (EU1 & EU0 & EKd). cbn [lp nextO] in EU1, EU0, EKd.
  destruct (lev_Gs (S m0) l' Hm' HN' HL') as (HGs & EGs). cbn [lp nextO] in HGs, EGs.
  pose proof (lev_Lp (S m0) l' Hm' HN' HL') as HLp. cbn [lp nextO] in HLp.
  pose proof (lev_pa (S m0) l' Hm' HN' HL') as Pa. cbn [lp nextO] in Pa.
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (lvK m0 p Ep) as EK. apply Z.eqb_eq in EK. rewrite Uo_eq, Kt_eq in EK.
  replace (4 * p + 11 - 1)%nat with p' in EK by lia.
  pose proof (lvU m0 p Ep) as HzA. apply Z.leb_le in HzA. rewrite Uo_eq in HzA.
  replace (4 * p + 11)%nat with (pk (S (S m0))) in HzA by lia.
  destruct (level_closed (S m0)) as (_ & _ & _ & HAe & HBe & _). cbv zeta in HAe, HBe.
  assert (EP : (pk (S (S m0)) - 1 = p')%nat) by lia.
  set (e := Z.of_N (a + 2) - tAz l + eAz (S m0)).
  assert (Htp3 : (3 <= Z.to_N (tpz (S m0) l))%N) by (unfold tpz, eBz, eAz, aL; lia).
  assert (HtA3 : (3 <= Z.to_N (tAz l))%N) by lia.
  assert (HK1 : Forall (le 2%nat) K1) by (apply K1_ge2; exact HKA).
  assert (PA : PreI K1 (pk (S (S m0))) (Z.to_N (tAz l)) (Z.to_N (tAz l)) (eAk (S (S m0)))).
  { pose proof (preI_odd (tAz l) HtA) as H. replace (tAz l - tAz l + eAz (S m0)) with (eAk (S (S m0))) in H by (rewrite HAe; unfold eAz, aL; lia).
    exact H. }
  assert (LBA : Z.of_N (Z.to_N (tpz (S m0) l)) - Z.of_N (Z.to_N (tAz l)) = eBk (S (S m0)) - eAk (S (S m0))).
  { rewrite HAe, HBe. unfold tpz, eBz, eAz, aL in *. lia. }
  assert (PT : PreI K1 (pk (S (S m0))) (Z.to_N (tAz l)) (a + 2) e).
  { pose proof (preI_odd (Z.of_N (a + 2)) ltac:(unfold cFz, eAz in *; lia)) as H. rewrite N2Z.id in H. exact H. }
  pose proof (pinch_gap (S m0) K1 (Z.to_N (tpz (S m0) l)) (Z.to_N (tAz l)) HK1 Htp3 HtA3 PA LBA HzA HGs a e G X PT) as R.
  rewrite EP in R.
  specialize (R ltac:(unfold e, cFz, eAz in *; lia) ltac:(unfold e, cFz, eAz in *; lia) HX).
  assert (ED : map N.to_nat (deb p c gA gB (kOf l)) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 (S kk)))).
  { rewrite Ekk. destruct HN as (Hp & HgA & HgB & HCs). apply (deb_dstk p c gA gB Hp HgA HgB HCs). apply kStop_affL. }
  assert (EK1 : map N.to_nat (skipn 2 (lTkA l')) = K1).
  { cbn [lTkA nextO]. unfold nTkAo. cbn [app skipn]. unfold K1n. rewrite map_app, ED. reflexivity. }
  assert (EKA : map N.to_nat (lTkA l') = [2%nat; N.to_nat (Z.to_N (tpz (S m0) l))] ++ K1).
  { cbn [lTkA nextO]. unfold nTkAo. cbn [app map]. unfold K1n. rewrite map_app, ED. reflexivity. }
  rewrite EK1, EKA. cbn [lp nextO].
  replace (Z.to_N (6 * LN_ p' - 298 * aL (S m0) - 122)) with (N.of_nat (GsP (S m0))) by (rewrite <- EGs, <- nat_N_Z, N2Z.id; reflexivity).
  replace (Z.to_N (Z.of_N a - cFz)) with (Z.to_N (e - Kturn p' - Kd p')) by (unfold e, cFz, eAz; lia).
  exact R.
Qed.
End Odd.
