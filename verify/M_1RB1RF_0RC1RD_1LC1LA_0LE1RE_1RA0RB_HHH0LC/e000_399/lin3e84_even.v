From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e23_end.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3c3_marker lin3d16_seeds lin3d25_train lin3d26_debris lin3d27_death lin3d38_level0 lin3e16_child lin3e23_body lin3e25_body lin3e57_fun lin3e65_const lin3e69_lci lin3e69_easy lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e67_step lin3e70_chk lin3e70_step lin3e70_real lin3e71_step lin3e72_run lin3e72_join lin3e73_lke lin3e70_next lin3e84_gen lin3e84_odd.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
#[local] Set Default Proof Using "All".
Section Even.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (kOf l).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation K1 := (K1Z (lp l) (lc l) (kOf l) (lgA l) (lgB l) ++ map N.to_nat (lTkA l)).
Local Notation l' := (nextE (S m0) l).
Local Notation p' := (4 * lp l + 10)%nat.
Lemma real_nextE : RealL (S m0) l'. Proof. exact (stepE_closed m0 l Hm He HR). Qed.
Lemma evC_real : evC p c kk gA gB (lNA l) 0 = true.
Proof. destruct HR as (_ & HN & HL & HNA). exact (evC_all m0 l Hm He HN HL HNA). Qed.
Lemma lock_even : 15 * tAzE l - tpE15 p c kk gA gB = 15 * eAz (S m0).
Proof.
  destruct HR as (HS & HN & HL & HNA).
  pose proof (runE_all m0 l Hm He HN HL HNA) as HB.
  pose proof (evenC_run m0 (WE m0) l (proj1 HL) HB) as HC.
  pose proof HN as (_ & _ & _ & HCs).
  exact (lockEB_eq _ _ (lock_from_LCIE m0 (WE m0) l HN HL HC (LCIE_all m0 l (proj1 HL) HCs))).
Qed.
Theorem preI_even (t : Z) : F * F + 6 <= t ->
  PreI K1 (pk (S (S m0))) (Z.to_N (tAzE l)) (Z.to_N t) (t - tAzE l + eAz (S m0)).
Proof.
  intro Ht. pose proof HR as (HS & HN & HL & HNA). destruct HS as (HKA & HKB & MA & MB & _).
  destruct (prefE m0 l Hm He HN HL t Ht) as [HT HRm].
  pose proof evC_real as HC0. pose proof (chC_all m0 l Hm He HN HL) as HCh.
  pose proof (tA_lbE m0 l Hm He HN HL) as HtA. pose proof lock_even as HLk.
  pose proof (LN_allE l) as LN. apply Z.eqb_eq in LN.
  pose proof (lev_p m0 l ltac:(lia) HN HL) as Ep.
  assert (HF0 : 0 <= F * F) by nia.
  intros G X HX.
  destruct (pre_childE p c kk gA gB (lNA l) 0 (WE m0) KAc KBc HKA HKB MA (MB O) (Z.to_N t) G X HC0 HT HCh HRm HX)
    as (sf & nf & gf & HsL & EU & Eg & EN & Rn).
  rewrite (Qn_pk m0 p Ep) in HsL, Eg, Rn.
  exists (N.to_nat sf), nf, gf. split; [exact HsL|]. split; [|split].
  - rewrite Z2N.id in Eg by lia. lia.
  - rewrite Z2N.id by lia. lia.
  - rewrite <- !app_assoc. exact Rn.
Qed.
Definition cFzE : Z := tAzE l + 8 * LN_ p' - 3 * Z.of_nat p' + 178 * aL (S m0) + 53.
Theorem pinch_even (a : N) (G : nat) X : cFzE <= Z.of_N a -> Fin X ->
  Barr0 (retS (map N.to_nat (skipn 2 (lTkA l'))) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  lin3e23_end.Start (lp l') (map N.to_nat (lTkA l')) (Z.to_N (6 * LN_ p' - 298 * aL (S m0) - 122)) (Z.to_N (Z.of_N a - cFzE))
    (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. destruct real_nextE as (HS' & HN' & HL' & HNA').
  pose proof HR as (HS & HN & HL & HNA). pose proof HS as (HKA & HKB & MA & MB & _).
  pose proof (tA_lbE m0 l Hm He HN HL) as HtA. pose proof lock_even as HLk.
  assert (HF0 : 0 <= F * F) by nia.
  assert (Hm' : (1 <= S m0)%nat) by lia.
  pose proof (lev_Q (S m0) l' ltac:(first [exact Hm' | exact HN' | exact HL']) ltac:(first [exact HL' | exact HN'])) as EQ. cbn [lp nextE] in EQ.
  destruct (lev_U (S m0) l' Hm' HN' HL') as (EU1 & EU0 & EKd). cbn [lp nextE] in EU1, EU0, EKd.
  destruct (lev_Gs (S m0) l' Hm' HN' HL') as (HGs & EGs). cbn [lp nextE] in HGs, EGs.
  pose proof (lev_Lp (S m0) l' Hm' HN' HL') as HLp. cbn [lp nextE] in HLp.
  pose proof (lev_pa (S m0) l' Hm' HN' HL') as Pa. cbn [lp nextE] in Pa.
  pose proof (lev_p m0 l ltac:(lia) HN HL) as Ep.
  pose proof (lvK m0 p Ep) as EK. apply Z.eqb_eq in EK. rewrite Uo_eq, Kt_eq in EK.
  replace (4 * p + 11 - 1)%nat with p' in EK by lia.
  pose proof (lvU m0 p Ep) as HzA. apply Z.leb_le in HzA. rewrite Uo_eq in HzA.
  replace (4 * p + 11)%nat with (pk (S (S m0))) in HzA by lia.
  destruct (level_closed (S m0)) as (_ & _ & _ & HAe & HBe & _). cbv zeta in HAe, HBe.
  assert (EP : (pk (S (S m0)) - 1 = p')%nat) by lia.
  set (e := Z.of_N (a + 2) - tAzE l + eAz (S m0)).
  assert (Htp3 : (3 <= Z.to_N (tpzE (S m0) l))%N) by (unfold tpzE, eBz, eAz, aL; lia).
  assert (HtA3 : (3 <= Z.to_N (tAzE l))%N) by lia.
  destruct (evC_facts _ _ _ _ _ _ _ evC_real) as (_ & _ & _ & _ & _ & Haff & HmR0 & _).
  assert (HK1 : Forall (le 2%nat) K1).
  { unfold K1Z. apply Forall_app. split; [|exact HKA]. cbn [app].
    apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. apply dstk_ge2. }
  assert (PA : PreI K1 (pk (S (S m0))) (Z.to_N (tAzE l)) (Z.to_N (tAzE l)) (eAk (S (S m0)))).
  { pose proof (preI_even (tAzE l) HtA) as H. replace (tAzE l - tAzE l + eAz (S m0)) with (eAk (S (S m0))) in H by (rewrite HAe; unfold eAz, aL; lia).
    exact H. }
  assert (LBA : Z.of_N (Z.to_N (tpzE (S m0) l)) - Z.of_N (Z.to_N (tAzE l)) = eBk (S (S m0)) - eAk (S (S m0))).
  { rewrite HAe, HBe. unfold tpzE, eBz, eAz, aL in *. lia. }
  assert (PT : PreI K1 (pk (S (S m0))) (Z.to_N (tAzE l)) (a + 2) e).
  { pose proof (preI_even (Z.of_N (a + 2)) ltac:(unfold cFzE, eAz in *; lia)) as H. rewrite N2Z.id in H. exact H. }
  pose proof (pinch_gap (S m0) K1 (Z.to_N (tpzE (S m0) l)) (Z.to_N (tAzE l)) HK1 Htp3 HtA3 PA LBA HzA HGs a e G X PT) as R.
  rewrite EP in R.
  specialize (R ltac:(unfold e, cFzE, eAz in *; lia) ltac:(unfold e, cFzE, eAz in *; lia) HX).
  destruct HN as (Hp & HgA & HgB & HCs).
  assert (ED : map N.to_nat (deb p c gA gB kk) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 kk))).
  { apply (deb_dstk p c gA gB Hp HgA HgB HCs). exact Haff. }
  assert (ER : N.to_nat (reTokE l) = (3 + Z.to_nat (mRE p c kk gA gB))%nat) by (unfold reTokE; lia).
  assert (EK1 : map N.to_nat (skipn 2 (lTkA l')) = K1).
  { cbn [lTkA nextE]. unfold nTkAe. cbn [app skipn]. unfold K1Z. rewrite !map_cons, map_app, ED, ER. reflexivity. }
  assert (EKA : map N.to_nat (lTkA l') = [2%nat; N.to_nat (Z.to_N (tpzE (S m0) l))] ++ K1).
  { cbn [lTkA nextE]. unfold nTkAe. cbn [app map]. unfold K1Z. rewrite map_app, ED, ER. reflexivity. }
  rewrite EK1, EKA. cbn [lp nextE].
  replace (Z.to_N (6 * LN_ p' - 298 * aL (S m0) - 122)) with (N.of_nat (GsP (S m0))) by (rewrite <- EGs, <- nat_N_Z, N2Z.id; reflexivity).
  replace (Z.to_N (Z.of_N a - cFzE)) with (Z.to_N (e - Kturn p' - Kd p')) by (unfold e, cFzE, eAz; lia).
  exact R.
Qed.
End Even.
