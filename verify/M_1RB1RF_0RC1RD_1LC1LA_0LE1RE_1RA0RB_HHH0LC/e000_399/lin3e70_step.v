From L3 Require lin3s13_konst lin3s2_train lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d16_seeds lin3d25_comp lin3d26_debris lin3e23_body lin3e23_seq lin3e56_memo lin3e57_fun lin3e63_step lin3e65_tail lin3e65_use lin3e65_const lin3e67_next lin3e67_step lin3e67_lock lin3e70_chk lin3e70_alg lin3e70_next.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section StepE.
Variables (m : nat) (w : EWit) (l : Lv).
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (kOf l).
Local Notation Qn := (4 * lp l + 11)%nat.
Definition tAzE : Z := N15E p c kk gA gB / 15 + 6.
Definition tpzE : Z := tAzE + eBz m - eAz m.
Definition evenC : bool :=
  Nat.eqb Qn (pk (S m)) && evC p c kk gA gB (lNA l) 0 &&
  evT p c kk gA gB w (Z.to_N tpzE) && evT p c kk gA gB w (Z.to_N tAzE) && chC p c kk gA gB w &&
  roomE p c kk gA gB (Z.to_N tpzE) && roomE p c kk gA gB (Z.to_N tAzE) &&
  (15 * (tAzE - 6) =? N15E p c kk gA gB) &&
  (0 <=? lin3s9_uo.UoQ Qn + zAk m) &&
  (lin3s9_uo.UoQ (Qn - 1) - lin3s13_konst.KturnF13 (Qn - 1) =? -4) && (gBk m <=? lin3s2_train.pw2 Qn).
Definition lockEB : bool := 15 * tAzE - tpE15 p c kk gA gB =? 15 * eAz m.
Definition reTokE : N := Z.to_N (3 + mRE p c kk gA gB).
Definition nTkAe : list N := [2%N; Z.to_N tpzE] ++ [2%N; reTokE] ++ deb p c gA gB kk ++ lTkA l.
Definition nTkBe : list N := [2%N; Z.to_N (tokB1Z m); 2%N; Z.to_N tAzE] ++ [2%N; reTokE] ++ deb p c gA gB kk ++ lTkA l.
Definition nextE : Lv :=
  mkLv (4 * p + 10) (cstF (4 * p + 10)) (lin3s9_uo.UoQ Qn + zAk m) (gBk m) (WB (4 * p + 10) - 2) nTkAe nTkBe
       (Z.to_N (lin3s2_train.pw2 Qn + 1200 * aL m + 676)) (Z.to_N (WB (4 * p + 10) - 2)) 0 0.
End StepE.
Lemma lockEB_ok m l : 15 * tAzE l - tpE15 (lp l) (lc l) (kOf l) (lgA l) (lgB l) = 15 * eAz m -> lockEB m l = true.
Proof. unfold lockEB. intro H. apply Z.eqb_eq. exact H. Qed.
Lemma lockEB_eq m l : lockEB m l = true -> 15 * tAzE l - tpE15 (lp l) (lc l) (kOf l) (lgA l) (lgB l) = 15 * eAz m.
Proof. unfold lockEB. intro H. apply Z.eqb_eq. exact H. Qed.
Lemma evT_3 p c k gA gB w t : evT p c k gA gB w t = true -> (3 <= t)%N.
Proof. unfold evT. intro H. do 3 (apply andb_prop in H as [H _]). apply N.leb_le in H. exact H. Qed.
Theorem stepE0 m w l : lvSt l -> NumL l -> evenC m w l = true -> lockEB m l = true -> lvSt (nextE m l) /\ NumL (nextE m l).
Proof.
  intros (HKA & HKB & MA & MB & _) (Hp & HgA & HgB & HC) HB HLk.
  unfold evenC in HB. do 10 (apply andb_prop in HB as [HB ?]).
  apply lockEB_eq in HLk.
  apply Nat.eqb_eq in HB. rename HB into EQ.
  match goal with Hx : evC _ _ _ _ _ _ _ = true |- _ => rename Hx into HC0 end.
  match goal with Hx : evT _ _ _ _ _ _ (Z.to_N (tpzE m l)) = true |- _ => rename Hx into TB end.
  match goal with Hx : evT _ _ _ _ _ _ (Z.to_N (tAzE l)) = true |- _ => rename Hx into TA end.
  match goal with Hx : chC _ _ _ _ _ _ = true |- _ => rename Hx into HCh end.
  match goal with Hx : roomE _ _ _ _ _ (Z.to_N (tpzE m l)) = true |- _ => rename Hx into RB end.
  match goal with Hx : roomE _ _ _ _ _ (Z.to_N (tAzE l)) = true |- _ => rename Hx into RA end.
  match goal with Hx : (15 * (tAzE l - 6) =? _) = true |- _ => apply Z.eqb_eq in Hx; rename Hx into LN end.
  match goal with Hx : (_ =? -4) = true |- _ => apply Z.eqb_eq in Hx; rename Hx into HU4 end.
  match goal with Hx : (gBk m <=? _) = true |- _ => apply Z.leb_le in Hx; rename Hx into HzB2 end.
  match goal with Hx : (0 <=? lin3s9_uo.UoQ _ + zAk m) = true |- _ => apply Z.leb_le in Hx; rename Hx into HzA end.
  set (p := lp l) in *. set (c := lc l) in *. set (gA := lgA l) in *. set (gB := lgB l) in *. set (kk := kOf l) in *.
  pose proof (evT_3 _ _ _ _ _ _ _ TB) as T3p. pose proof (evT_3 _ _ _ _ _ _ _ TA) as T3a.
  assert (Etp : Z.of_N (Z.to_N (tpzE m l)) = tpzE m l) by lia.
  assert (EtA : Z.of_N (Z.to_N (tAzE l)) = tAzE l) by lia.
  destruct (level_closed m) as (_ & _ & _ & HAe & HBe & _). cbv zeta in HAe, HBe.
  rewrite EQ in *.
  rewrite Uo_eq in HzA. rewrite Uo_eq, Kt_eq in HU4.
  pose proof (gapB_val m ltac:(apply Z.eqb_eq; rewrite Uo_eq, Kt_eq; exact HU4)) as EgB. fold (aL m) in EgB. fold (gBk m) in EgB.
  rewrite lin3s2_train.pw2_eq in HzB2.
  assert (HzB : 0 <= gapB m) by (rewrite EgB; unfold gBk, aL; lia).
  assert (HzB2' : gapB m <= 2 ^ muZ (pk (S m))) by (rewrite EgB; exact HzB2).
  assert (HmR0 : 0 <= mRE p c kk gA gB /\ affL p c kk (gA - cUA c) (gB - cUB c) = true).
  { pose proof HC0 as H0. unfold evC in H0. do 13 (apply andb_prop in H0 as [H0 ?]).
    split; [|assumption]. match goal with Hx : (0 <=? mRE _ _ _ _ _) = true |- _ => apply Z.leb_le in Hx; exact Hx end. }
  destruct HmR0 as [HmR0 Haff].
  pose proof (MB O) as MB0'.
  set (KAc := map N.to_nat (lTkA l)) in *. set (KBc := map N.to_nat (lTkB l)) in *.
  set (K1 := K1Z p c kk gA gB ++ KAc).
  assert (PI : forall t e, evT p c kk gA gB w t = true -> roomE p c kk gA gB t = true ->
                 15 * Z.of_N t - tpE15 p c kk gA gB = 15 * e -> PreI K1 (pk (S m)) (Z.to_N (tAzE l)) t e).
  { intros t e HT HR HL G X HX.
    destruct (pre_childE p c kk gA gB (lNA l) 0 w KAc KBc HKA HKB MA MB0' t G X HC0 HT HCh HR HX)
      as (sf & nf & gf & HsL & EU & Eg & EN & Rn).
    fold p in EQ. rewrite EQ in HsL, Eg, Rn.
    exists (N.to_nat sf), nf, gf. split; [exact HsL|]. split; [lia|]. split; [lia|].
    unfold K1. rewrite <- !app_assoc. exact Rn. }
  assert (HK1 : Forall (le 2%nat) K1).
  { unfold K1, K1Z. apply Forall_app. split; [|exact HKA]. cbn [app].
    apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. apply dstk_ge2. }
  assert (LB : 15 * Z.of_N (Z.to_N (tpzE m l)) - tpE15 p c kk gA gB = 15 * eBk (S m)).
  { rewrite Etp, HBe. unfold tpzE, eAz, eBz, aL in *. fold p c gA gB kk. lia. }
  assert (LA' : 15 * Z.of_N (Z.to_N (tAzE l)) - tpE15 p c kk gA gB = 15 * eAk (S m)).
  { rewrite EtA, HAe. unfold eAz, aL in HLk. exact HLk. }
  assert (LBA : Z.of_N (Z.to_N (tpzE m l)) - Z.of_N (Z.to_N (tAzE l)) = eBk (S m) - eAk (S m)) by lia.
  destruct (memo_nextG m K1 (Z.to_N (tpzE m l)) (Z.to_N (tAzE l)) HK1 T3p T3a
              (PI _ _ TB RB LB) (PI _ _ TA RA LA') LBA HzA HzB2') as (GA2 & GB2 & NA1 & NB1 & NB01 & EH).
  assert (ED : map N.to_nat (deb p c gA gB kk) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 kk))).
  { apply (deb_dstk p c gA gB Hp HgA HgB HC). exact Haff. }
  assert (ER : N.to_nat (reTokE l) = (3 + Z.to_nat (mRE p c kk gA gB))%nat) by (unfold reTokE; fold p c gA gB kk; lia).
  assert (EKA : map N.to_nat (nTkAe m l) = KAg K1 (Z.to_N (tpzE m l))).
  { unfold nTkAe, KAg, K1, K1Z. fold p c gA gB kk. rewrite !map_app, ED. cbn [map app]. rewrite ER. reflexivity. }
  assert (EKB : map N.to_nat (nTkBe m l) = KBg m K1 (Z.to_N (tAzE l))).
  { unfold nTkBe, KBg, K1, K1Z. fold p c gA gB kk. rewrite !map_app, ED. cbn [map app]. rewrite ER.
    pose proof (tokB1_val m) as ET. replace (N.to_nat (Z.to_N (tokB1Z m))) with (tokB1 m) by lia. reflexivity. }
  assert (EP : (4 * p + 10 = pk (S m) - 1)%nat) by lia.
  split.
  - unfold lvSt, nextE, MemoSt. cbn [lp lc lgA lgB lNA lTkA lTkB lgSB]. fold p c gA gB.
    rewrite EKA, EKB, EP, EQ, Uo_eq.
    replace (Z.to_nat (gBk m)) with (gBn' m) by (unfold gBn'; rewrite EgB; reflexivity).
    change (Z.to_nat (Uout (pk (S m)) + zAk m)) with (gAn' m).
    split; [exact GA2|]. split; [exact GB2|]. split; [apply NA1|]. split; [intro NBx; apply NB1|].
    intros NB0 HN0. apply NB01.
    rewrite lin3s2_train.pw2_eq in HN0. unfold aL in HN0. lia.
  - unfold NumL, nextE. cbn [lp lc lgA lgB]. fold p.
    split; [lia|]. split; [rewrite EQ, Uo_eq; exact HzA|]. split; [unfold gBk, aL; lia | apply cstF_ok].
Qed.
Definition LCIE (l : Lv) : bool :=
  LkE (lp l) (lc l) (tbE (S (S (lp l))) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))) =? 54 * Z.of_nat (lp l) + 21 + 6 * cUB (lc l).
Lemma evenC_facts m w l : evenC m w l = true ->
  evC (lp l) (lc l) (kOf l) (lgA l) (lgB l) (lNA l) 0 = true /\
  15 * (tAzE l - 6) = N15E (lp l) (lc l) (kOf l) (lgA l) (lgB l) /\ (4 * lp l + 11 = pk (S m))%nat.
Proof.
  intro HB. unfold evenC in HB. do 10 (apply andb_prop in HB as [HB ?]). split; [assumption|]. split.
  - match goal with Hx : (15 * (tAzE l - 6) =? _) = true |- _ => apply Z.eqb_eq in Hx; exact Hx end.
  - apply Nat.eqb_eq in HB. exact HB.
Qed.
Lemma lock_arith (tA T0 NN LK a UA UB gA gB zp : Z) :
  NN - T0 = 5 * (LK + 6 * (4 * (gA - UA) + (gB - UB))) -> 15 * (tA - 6) = NN -> LK = 54 * zp + 21 + 6 * UB ->
  zp = 46 * a + 12 -> gA - UA = -266 - 538 * a -> gB = 834 + 1382 * a ->
  15 * tA - T0 = 15 * (-53 - 178 * (4 * a + 1)).
Proof. intros. lia. Qed.
Lemma LCIE_ok l : LCIE l = true ->
  LkE (lp l) (lc l) (tbE (S (S (lp l))) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))) = 54 * Z.of_nat (lp l) + 21 + 6 * cUB (lc l).
Proof. unfold LCIE. intro HL. apply Z.eqb_eq. exact HL. Qed.
Theorem lock_from_LCIE m0 w l : NumL l -> LockedL m0 l -> evenC (S m0) w l = true -> LCIE l = true -> lockEB (S m0) l = true.
Proof.
  intros (Hp & HgA & HgB & HC) (Ep & EgB & EgA) HB HL.
  destruct (evenC_facts _ _ _ HB) as (HC0 & LN & _).
  destruct (evC_facts _ _ _ _ _ _ _ HC0) as (Hp3 & Hk2 & _ & _ & _ & HLf & _ & F1 & F2 & F3 & F4 & F5).
  pose proof (affL_ok (lp l) (lc l) (lgA l) (lgB l) Hp (kOf l) O HLf (kOf l - 1)%nat ltac:(lia)) as HA.
  destruct (affOK_ok (lp l) (lc l) (lgA l) (lgB l) (kOf l - 1)%nat HA) as ((_ & _ & _ & HG) & _).
  replace (S (kOf l - 1)) with (kOf l) in HG by lia.
  pose proof (lock_algE (lp l) (lc l) (kOf l) (lgA l) (lgB l) ltac:(lia) ltac:(lia) F1 F2 F5 F3 F4) as EA.
  pose proof (LCIE_ok l HL) as HL'.
  apply lockEB_ok. unfold eAz. rewrite aL_S.
  assert (Epz : Z.of_nat (lp l) = 46 * aL m0 + 12) by (cbn [pk] in Ep; unfold aL; lia).
  exact (lock_arith _ _ _ _ _ _ _ _ _ _ EA LN HL' Epz EgA EgB).
Qed.
Theorem stepEL m0 w l : lvSt l -> NumL l -> LockedL m0 l -> evenC (S m0) w l = true -> LCIE l = true ->
  lvSt (nextE (S m0) l) /\ NumL (nextE (S m0) l) /\ LockedL (S m0) (nextE (S m0) l).
Proof.
  intros HS HN HLk HB HL.
  pose proof (lock_from_LCIE m0 w l HN HLk HB HL) as HLo.
  destruct (stepE0 (S m0) w l HS HN HB HLo) as [S1 N1].
  split; [exact S1|]. split; [exact N1|].
  unfold evenC in HB. do 10 (apply andb_prop in HB as [HB ?]). apply Nat.eqb_eq in HB.
  change (S (4 * lp l + 10) = pk (S (S m0)) /\ gBk (S m0) = gBk (S m0) /\
          lin3s9_uo.UoQ (4 * lp l + 11) + zAk (S m0) - lin3s9_uo.UoQ (S (4 * lp l + 10)) = zAk (S m0)).
  split; [lia|]. split; [reflexivity|].
  replace (S (4 * lp l + 10)) with (4 * lp l + 11)%nat by lia. lia.
Qed.
