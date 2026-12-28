(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb d27_to_d36_late
 d27_to_s14_ffast e0_to_e0_fastphi e12_to_e12_place e15_to_e17_bval e1b_to_e1b_sim8 e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e63_to_e72_lev
 e68_to_e70_alg e9_to_e16_pi m3_to_s6_dd r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e70_next.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_comp lin3d16_seeds lin3d18_frame lin3d18_comp lin3d18_lock lin3d20_eA
 lin3d24_leftend lin3d25_comp lin3d26_hand lin3d36_late lin3d38_level0 lin3d44_partial lin3e23_body lin3e23_seq lin3e25_body lin3e57_ev lin3e57_fun
 lin3e65_tail lin3e65_use lin3e65_const lin3e67_pre lin3e67_next.
Definition PreI (K1 : list nat) (Q : nat) (tA : N) (t : N) (e : Z) : Prop := forall (G : nat) X, Fin X ->
  exists sf nf gf, (sf <= 2 * Lp Q)%nat /\ Z.of_nat gf = UO Q lin3t_round.t1 sf + e /\
    Z.of_nat nf + 3 * Z.of_nat sf = Z.of_N tA - 6 /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ K1) ([S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (K1 ++ KA)) nf (enc (phiO Q sf)) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Section NextG.
Variables (m : nat) (K1n : list nat) (tp tA : N).
Local Notation Q := (pk (S m)).
Local Notation p' := (pk (S m) - 1)%nat.
Hypothesis HK1 : Forall (le 2%nat) K1n.
Hypothesis Htp : (3 <= tp)%N.
Hypothesis HtA : (3 <= tA)%N.
Hypothesis PB : PreI K1n Q tA tp (eBk (S m)).
Hypothesis PA : PreI K1n Q tA tA (eAk (S m)).
Hypothesis LBA : Z.of_N tp - Z.of_N tA = eBk (S m) - eAk (S m).
Hypothesis HzA : 0 <= Uout (pk (S m)) + zAk m.
Hypothesis HzB2 : gapB m <= 2 ^ muZ (pk (S m)).
Definition KAg : list nat := [2%nat; N.to_nat tp] ++ K1n.
Definition KBg : list nat := [2%nat; tokB1 m; 2%nat; N.to_nat tA] ++ K1n.
Local Notation gAn' := (lin3e67_next.gAn' m).
Local Notation gBn' := (lin3e67_next.gBn' m).
Local Notation HBn := (lin3e67_next.HBn m).
Lemma SpQg : S p' = Q. Proof. pose proof (pk_ge (S m)). lia. Qed.
Lemma HBn_valg : Z.of_nat HBn = 2 ^ muZ Q + 1200 * Z.of_nat (Lp m) + 676.
Proof.
  unfold lin3e67_next.HBn, mA. rewrite SpQg.
  assert (E : eA p' gAn' gBn' 0 = zAk m).
  { unfold eA. cbn [eAB fst]. unfold eA0. rewrite SpQg. unfold lin3e67_next.gAn'. lia. }
  rewrite E. pose proof (gSB_locked m) as G. unfold aL in G.
  assert (0 <= 2 ^ muZ Q) by (apply Z.pow_nonneg; lia).
  rewrite mmem_S; [lia|]. rewrite <- G. lia.
Qed.
Lemma hA_valg : Z.of_nat (tokB1 m - 2) = Hblank Q (eAk (S m)) 1 gAn'.
Proof.
  pose proof (tokB1_val m) as ET. unfold tokB1Z in ET.
  assert (H2 : (2 <= tokB1 m)%nat) by (unfold tokB1; lia).
  destruct (level_closed m) as (_ & _ & _ & HAe & _). cbv zeta in HAe.
  pose proof (cA_closed m) as HcA. unfold cA in HcA.
  unfold Hblank, lin3e67_next.gAn'. change (gterm 1) with 24. rewrite HAe. unfold zAk, aL in *. lia.
Qed.
Lemma runB_g (r : side) : Fin r ->
  Barr0 (retS KAg ([S0]^^HBn *> r)) -[tm]->+
  cfgR (ls 0inf (KBg ++ KA)) 2 (enc (phiO p' (fresh p'))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gBn' *> r).
Proof.
  intro Hr.
  destruct (PB HBn r Hr) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (level_closed m) as (_ & _ & _ & _ & HBe & _). cbv zeta in HBe.
  pose proof HBn_valg as EH.
  pose proof (tailB_run m (N.of_nat sf) (N.of_nat nf) (N.of_nat gf) (N.of_nat HBn) (ls 0inf (K1n ++ KA)) r
                (LateComp_all (S m) ltac:(lia)) ltac:(rewrite Nat2N.id; exact HsL)
                ltac:(rewrite Nat2N.id; lia) ltac:(lia)) as R2.
  rewrite !Nat2N.id in R2.
  assert (ET : tokB3 (N.of_nat sf) (N.of_nat nf) = N.to_nat tA) by (unfold tokB3; lia).
  rewrite ET in R2.
  change (ls 0inf (KBg ++ KA)) with (ls 0inf ((2%nat :: tokB1 m :: (2%nat :: N.to_nat tA :: K1n)) ++ KA)).
  rewrite (ls_two 0inf 2 (tokB1 m) (2%nat :: N.to_nat tA :: K1n) KA).
  rewrite (ls_two 0inf 2 (N.to_nat tA) K1n KA).
  eapply progress_trans; [exact R1|].
  exact R2.
Qed.
Lemma runA_g (r : side) : Fin r ->
  Barr0 (retS KBg r) -[tm]->+
  cfgR (ls 0inf (KAg ++ KA)) 2 (enc (phiO Q (fresh Q))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gAn' *> mk6 *> r).
Proof.
  intro Hr.
  assert (HX : Fin (mk6 *> r)) by (apply Fin_app; exact Hr).
  change (retS KBg r) with (retS (2%nat :: tokB1 m :: ([2%nat; N.to_nat tA] ++ K1n)) r).
  rewrite retS_two.
  destruct (PA (tokB1 m - 2)%nat (mk6 *> r) HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (sA_range (S m)) as [S1 S2]. destruct (U_eA (S m)) as [U1 U2].
  destruct (regimes (S m)) as (HT & _).
  pose proof (pk_ge (S m)) as HQ.
  destruct (child_comp1 Q (eAk (S m)) sf nf (sA (S m)) gf (tokB1 m - 2) gAn' (ls 0inf (K1n ++ KA)) (mk6 *> r)
              ltac:(lia) HsL HT (eA_mod4 (S m)) ltac:(lia) U1 ltac:(lia) (C1_at_sA (S m)) Eg hA_valg) as (mm & Hm & R2).
  rewrite (Vreg_lin Q nf sf HsL) in Hm.
  assert (ES : Sc Q = eAk (S m) - dk (S m)) by (unfold eAk; lia).
  assert (EF : Fc Q = eBk (S m) + 3 * eAk (S m) - 24 - dk (S m)) by (unfold eBk; lia).
  assert (Etok : (3 + mm)%nat = N.to_nat tp).
  { rewrite ES, EF in Hm. clear - Hm EN LBA Htp. lia. }
  rewrite Etok in R2.
  change (ls 0inf (KAg ++ KA)) with (ls 0inf ((2%nat :: N.to_nat tp :: K1n) ++ KA)).
  rewrite (ls_two 0inf 2 (N.to_nat tp) K1n KA).
  eapply progress_trans; [exact R1 | exact R2].
Qed.
Theorem memo_nextG :
  Forall (le 2%nat) KAg /\ Forall (le 2%nat) KBg /\
  (forall NAx, MemoAf p' KAg KBg gAn' NAx) /\ (forall NBx, MemoBf p' KAg KBg gAn' gBn' NBx) /\
  (forall NB0, (HBn <= NB0)%nat -> MemoB0f p' KAg KBg gAn' gBn' NB0) /\
  Z.of_nat HBn = 2 ^ muZ Q + 1200 * Z.of_nat (Lp m) + 676.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - unfold KAg. cbn [app]. apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact HK1.
  - unfold KBg. cbn [app]. apply Forall_cons; [apply le_n|]. apply Forall_cons; [unfold tokB1; lia|].
    apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact HK1.
  - intros NAx n v Hv _. apply progress_evstep. rewrite SpQg.
    exact (runA_g ([S0]^^n *> v) (Fin_pow n v Hv)).
  - intros NBx n v Hv _. apply progress_evstep. fold HBn.
    exact (runB_g (mk6 *> [S0]^^n *> v) (Fin_app mk6 _ (Fin_pow n v Hv))).
  - intros NB0 HN n v Hv Hn. apply progress_evstep. fold HBn.
    pose proof (runB_g ([S0]^^(n - HBn) *> v) (Fin_pow _ v Hv)) as R.
    assert (E : forall a b, [S0]^^a *> [S0]^^b *> v = [S0]^^(a + b) *> v)
      by (intros a b; rewrite lpow_add, Str_app_assoc; reflexivity).
    rewrite !E in R.
    assert (HgH : (gBn' <= HBn)%nat).
    { pose proof HBn_valg as EH. unfold lin3e67_next.gBn'. pose proof HzB2. lia. }
    replace (HBn + (n - HBn))%nat with n in R by lia.
    replace (gBn' + (n - HBn))%nat with (n - (HBn - gBn'))%nat in R by lia.
    exact R.
  - exact HBn_valg.
Qed.
End NextG.
End lin3e70_next.

Module lin3e70_step.
Import lin3d16_seeds lin3d25_comp lin3d26_debris lin3e23_body lin3e23_seq lin3e56_memo lin3e57_fun lin3e63_step lin3e65_tail lin3e65_use lin3e65_const
 lin3e67_next lin3e67_step lin3e67_lock lin3e70_chk lin3e70_alg lin3e70_next.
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
       (Z.to_N (lin3s2_train.pw2 Qn + 1200 * aL m + 676)) (Z.to_N (WB (4 * p + 10) - 2)).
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
    pose proof (tokB1_val m) as ET. replace (N.to_nat (Z.to_N (tokB1Z m))) with (tokB1 m) by (clear - ET T3a T3p;lia). reflexivity. }
  assert (EP : (4 * p + 10 = pk (S m) - 1)%nat) by lia.
  split.
  - unfold lvSt, nextE, MemoSt. cbn [lp lc lgA lgB lNA lTkA lTkB lgSB]. fold p c gA gB.
    rewrite EKA, EKB, EP, EQ, Uo_eq.
    replace (Z.to_nat (gBk m)) with (gBn' m) by (unfold gBn'; rewrite EgB; reflexivity).
    change (Z.to_nat (Uout (pk (S m)) + zAk m)) with (gAn' m).
    split; [exact GA2|]. split; [exact GB2|]. split; [apply NA1|]. split; [intro NBx; apply NB1|].
    intros NB0 HN0. apply NB01.
    rewrite lin3s2_train.pw2_eq in HN0. unfold aL in HN0. clear - EH EQ HN0 Hp T3a T3p p;lia.
  - unfold NumL, nextE. cbn [lp lc lgA lgB]. fold p.
    split; [(clear - EQ Hp T3a T3p p;lia)|]. split; [rewrite EQ, Uo_eq; exact HzA|]. split; [unfold gBk, aL; lia | apply cstF_ok].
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
End lin3e70_step.

Module lin3e70_two.
Import lin3e23_seq lin3e56_memo lin3e67_step lin3e67_lock lin3e70_step.
Definition Real (m0 : nat) (l : Lv) : Prop := lvSt l /\ NumL l /\ LockedL m0 l /\ lNA l <= WB (lp l).
Lemma next_NAE m l : lNA (nextE m l) <= WB (lp (nextE m l)).
Proof. unfold nextE. cbn [lNA lp]. lia. Qed.
Theorem stepE_R m0 w l : Real m0 l -> evenC (S m0) w l = true -> LCIE l = true -> Real (S m0) (nextE (S m0) l).
Proof.
  intros (HS & HN & HL & _) HB HI.
  destruct (stepEL m0 w l HS HN HL HB HI) as (S1 & N1 & L1).
  split; [exact S1|]. split; [exact N1|]. split; [exact L1 | apply next_NAE].
Qed.
End lin3e70_two.

Module lin3e70_real.
Import lin3e56_memo lin3e63_step lin3e65_child lin3e69_easy lin3e69_size lin3d16_seeds lin3e70_child lin3e70_chk lin3e70_step lin3e70_two.
Local Opaque Z.of_nat N.of_nat Z.to_N Z.of_N.
Theorem N15E_div p c k gA gB : exists w, N15E p c k gA gB = 15 * w.
Proof.
  unfold N15E, UcR. replace (2 * p + 4)%nat with (2 * (p + 2))%nat by lia. rewrite FF_16.
  destruct (pow16_15 (p + 2 + 1)) as [q [_ E]]. rewrite E.
  set (Y := YzL p c k gA gB - 8 * Z.of_nat p - 30). set (A := cntE (S (S p)) p (G2E p c k gA gB)).
  set (B := Z.of_N (FbT p c k gA gB (hbE p c k gA gB)) - 4). set (P := Z.of_nat (2 * (p + 2))).
  exists (22 * (15 * q * q + 2 * q) - 8 * (P + 3) * (15 * q + 1 + 1) - 2 * (15 * q + 1) * Y + A + B + 10 * q + 20 * Z.of_nat p + 73).
  clearbody Y A B P. ring.
Qed.
Local Transparent Z.of_nat N.of_nat Z.to_N Z.of_N.
Lemma LN_allE l : (15 * (tAzE l - 6) =? N15E (lp l) (lc l) (kOf l) (lgA l) (lgB l)) = true.
Proof.
  unfold tAzE. destruct (N15E_div (lp l) (lc l) (kOf l) (lgA l) (lgB l)) as [w E]. apply Z.eqb_eq. rewrite E.
  replace (15 * w) with (w * 15) by ring. rewrite Z.div_mul by lia. ring.
Qed.
Definition runE (m : nat) (w : EWit) (l : Lv) : bool :=
  evC (lp l) (lc l) (kOf l) (lgA l) (lgB l) (lNA l) 0 &&
  evT (lp l) (lc l) (kOf l) (lgA l) (lgB l) w (Z.to_N (tpzE m l)) && evT (lp l) (lc l) (kOf l) (lgA l) (lgB l) w (Z.to_N (tAzE l)) &&
  chC (lp l) (lc l) (kOf l) (lgA l) (lgB l) w &&
  roomE (lp l) (lc l) (kOf l) (lgA l) (lgB l) (Z.to_N (tpzE m l)) && roomE (lp l) (lc l) (kOf l) (lgA l) (lgB l) (Z.to_N (tAzE l)).
Lemma evenC_run m0 w l : S (lp l) = pk (S m0) -> runE (S m0) w l = true -> evenC (S m0) w l = true.
Proof.
  intros E H. unfold runE in H. do 5 (apply andb_prop in H as [H ?]).
  unfold evenC.
  rewrite (lvG m0 (lp l) E), (lvU m0 (lp l) E), (LN_allE l), H.
  rewrite (lvK m0 (lp l) E).
  rewrite (proj2 (Nat.eqb_eq _ _) (Qn_pk m0 (lp l) E)).
  repeat match goal with Hx : _ = true |- _ => rewrite Hx; clear Hx end. reflexivity.
Qed.
Theorem stepE_realR m0 w l : Real m0 l -> runE (S m0) w l = true -> LCIE l = true -> Real (S m0) (nextE (S m0) l).
Proof.
  intros HR HB HI. destruct HR as (HS & HN & HL & HNA).
  exact (stepE_R m0 w l (conj HS (conj HN (conj HL HNA))) (evenC_run m0 w l (proj1 HL) HB) HI).
Qed.
End lin3e70_real.

Module lin3e73_lke.
Import lin3t_round lin3k_phi lin3b1_jump lin3d16_seeds lin3e16_child lin3e19_cert lin3s7_blk lin3e23_seq lin3e56_memo lin3e63_step lin3e35_cst
 lin3e69_lci lin3d25_window lin3e0_fastphi lin3m3_reent lin3e55_off lin3e55_chk lin3e70_chk lin3e70_alg lin3e70_step.
Lemma SWN_k1 n : Z.of_nat (lin3d25_window.SWN n) = k1 n.
Proof. rewrite lin3d25_window.SWN_eq. apply SW_k1. Qed.
Lemma SWF_k1 n : Z.of_nat (lin3m2_rcfg.SWF n) = k1 n.
Proof. rewrite lin3m2_rcfg.SWF_eq. apply SW_k1. Qed.
Lemma betaN_k P : lin3d39_inst.betaN P = k1 (S P) - 4 * k1 P - 6 * Z.of_nat P - 6.
Proof. unfold lin3d39_inst.betaN, lin3d39_inst.c1N. rewrite !SWN_k1. lia. Qed.
Lemma cAN_k P : lin3d39_inst.cAN P = 6 * Z.of_nat P + 8 + 3 * k1 P.
Proof. rewrite <- lin3s13_konst.cAN13_eq. apply cAN13_k. Qed.
Lemma UoN_k n : (1 <= n)%nat -> UoN n = 6 * LN_ n - 4 + k1 n - k3 n.
Proof. intro H. rewrite (UoN_gen n H). reflexivity. Qed.
Lemma pw2_k n : lin3s2_train.pw2 n = 6 * LN_ n + 2.
Proof. unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. apply pow_L. Qed.
Lemma Kturn_k n : lin3m2_rcfg.KturnF n = 6 * LN_ n - k1 (S n) + k1 n.
Proof. unfold lin3m2_rcfg.KturnF. rewrite Z.shiftl_1_l, pow_L, !SWF_k1. unfold LN_. lia. Qed.
Lemma KdC_k n : (1 <= n)%nat -> lin3s6_kd.KdC n = 2 * LN_ n - 2 * Z.of_nat n + 2 - k1 n.
Proof. intro H. rewrite (KdC_gen n H). reflexivity. Qed.
Lemma qKz_k j : qKz j = 2 * LN_ (S j) - 10 - 2 * Z.of_nat j.
Proof.
  unfold qKz. pose proof (lin3e17_law.LpN_Z (S j)) as E. unfold LN_.
  replace (2 * 4 ^ Z.of_nat (S (S j)) - 32 - 6 * Z.of_nat j) with ((2 * Z.of_N (LpN (S j)) - 10 - 2 * Z.of_nat j) * 3) by lia.
  apply Z.div_mul. lia.
Qed.
Lemma frW_k M : Z.of_N (lin3s7_blk.cellsW (frW M)) = k3 M.
Proof. unfold frW. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma cOfr_k n : (1 <= n)%nat ->
  Z.of_nat (lin3b1_jump.rl (enc (lin3e1b_fastphi2.phiONW2 n (2 * LpF n - 2)))) = 6 * Z.of_nat n + 11 + k3 n.
Proof.
  intro H. pose proof (cO_gen n H) as E. unfold cO, lin3e21_pass.s0N in E.
  rewrite lin3s5_child.phiONW2_eq, lin3e0_fastphi.LpF_eq. exact E.
Qed.
Lemma FcN_k Q : FcN Q = -4 * k1 Q - 12 * Z.of_nat Q - 17.
Proof.
  unfold FcN. rewrite betaN_k. unfold lin3b2_fast.cellsP. cbn [lin3e1b_fastphi2.phiFNW2 fst snd].
  rewrite lin3s5_child.phiONW2_eq. pose proof (cO0_k (S Q)) as E. unfold cO in E.
  rewrite Nat2Z.inj_add, E. change (Z.of_nat (tlen t1)) with 1. lia.
Qed.
Lemma mCE_k p : (1 <= p)%nat -> mCE p = 6 * LN_ p - 30 * Z.of_nat p - 61 - 15 * k1 (S p).
Proof.
  intro Hp. unfold mCE, mRzF, mReN, cstepN. rewrite (cOfr_k (S p) ltac:(lia)), (UoN_k (S p) ltac:(lia)), FcN_k, betaN_k.
  rewrite lin3e0_fastphi.LpF_eq. change (Z.of_nat (tlen t1)) with 1. rewrite N2Z.inj_mul. fold (LN_ p). change (Z.of_N 6) with 6.
  rewrite LN_S. lia.
Qed.
Theorem cnC_tb M q : (2 <= q)%nat -> cnC M q true = cnC M q false.
Proof.
  intro Hq. unfold cnC. rewrite !qKz_k, lin3e0_fastphi.LpF_eq.
  replace (S (q - 1)) with q by lia. replace (S (q - 1 - 1)) with (q - 1)%nat by lia.
  assert (EL : LN_ q = 4 * LN_ (q - 1) + 1) by (replace q with (S (q - 1)) at 1 by lia; apply LN_S).
  pose proof (lin3e9_unit.LpN_ge5 (q - 1) ltac:(lia)) as H5. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_mul. fold (LN_ (q - 1)).
  lia.
Qed.
Lemma cnC_k p tb : (2 <= p)%nat -> cnC (S (S p)) p tb = k3 (S (S p)) + 2 * LN_ p - 2 * Z.of_nat p - 2.
Proof.
  intro Hp. destruct tb; [|rewrite <- (cnC_tb (S (S p)) p Hp)]; unfold cnC; rewrite frW_k, qKz_k;
    replace (S (p - 1)) with p by lia; lia.
Qed.
Theorem LkE_gen p tb : (2 <= p)%nat ->
  LkE p (cstF p) tb - (54 * Z.of_nat p + 21 + 6 * lin3s9_uo.UoQ p) = 3 * lciD p.
Proof.
  intro Hp. unfold LkE, cstF, lciD. cbn [cUA cCA cUB]. unfold KdmE.
  rewrite (cnC_k p tb Hp), (UoN_k (S (S p)) ltac:(lia)), (UoN_k (S p) ltac:(lia)), (UoN_k p ltac:(lia)).
  rewrite betaN_k, pw2_k, cAN_k, WA_k, cAN13_k, (mCE_k p ltac:(lia)), Kturn_k, (KdC_k (p - 1) ltac:(lia)).
  rewrite !(UoQ_k (S p) ltac:(lia)), !(UoQ_k p ltac:(lia)).
  replace (S (S p) + p + 3)%nat with (S (2 * p + 4)) by lia.
  rewrite cells0_k, cOv_k, cO0_k, (U16c_k (2 * p + 4) ltac:(lia)), FF_k.
  rewrite lin3e0_fastphi.LpF_eq, N2Z.inj_mul. fold (LN_ p). change (Z.of_N 6) with 6.
  replace (S (p - 1)) with p by lia.
  assert (EL : LN_ p = 4 * LN_ (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; apply LN_S).
  rewrite !LN_S, EL.
  replace (S (2 * p + 4)) with (2 * p + 5)%nat by lia.
  set (L1 := LN_ (p - 1)). set (L2 := LN_ (2 * p + 4)).
  set (a0 := k1 (p - 1)). set (a := k1 (S p)). set (b := k3 (S p)). set (cc := k1 p). set (d := k3 p).
  set (a2 := k1 (S (S p))). set (b2 := k3 (S (S p))). set (e1 := k1 (2 * p + 4)). set (e3 := k3 (2 * p + 4)).
  set (f := k1 (2 * p + 5)). set (g := k1 (4 * p + 11)). set (db := Z.of_nat (debc (2 * p + 4))).
  replace (Z.of_nat (S p)) with (Z.of_nat p + 1) by lia.
  replace (Z.of_nat (S (S p))) with (Z.of_nat p + 2) by lia.
  replace (Z.of_nat (p - 1)) with (Z.of_nat p - 1) by lia.
  replace (Z.of_nat (4 * p + 11)) with (4 * Z.of_nat p + 11) by lia.
  replace (Z.of_nat (2 * p + 4)) with (2 * Z.of_nat p + 4) by lia.
  clearbody L1 L2 a0 a b cc d a2 b2 e1 e3 f g db. lia.
Qed.
Lemma LkE_c p c tb : cstOK p c = true -> LkE p c tb = LkE p (cstF p) tb /\ cUB c = lin3s9_uo.UoQ p.
Proof.
  intro H. unfold cstOK in H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with Hx : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in Hx end.
  split; [|symmetry; assumption]. unfold LkE, cstF. cbn [cUA cCA cUB].
  repeat match goal with Hx : _ = _ |- _ => rewrite Hx; clear Hx end. reflexivity.
Qed.
Lemma LCIE_spec l : LCIE l = true <->
  LkE (lp l) (lc l) (tbE (S (S (lp l))) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))) = 54 * Z.of_nat (lp l) + 21 + 6 * cUB (lc l).
Proof. unfold LCIE. apply Z.eqb_eq. Qed.
Theorem LCIE_iff l : (2 <= lp l)%nat -> cstOK (lp l) (lc l) = true -> (LCIE l = true <-> lciD (lp l) = 0).
Proof.
  intros Hp HC.
  destruct (LkE_c (lp l) (lc l) (tbE (S (S (lp l))) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))) HC) as [E1 E2].
  pose proof (LkE_gen (lp l) (tbE (S (S (lp l))) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))) Hp) as E.
  rewrite LCIE_spec, E1, E2. lia.
Qed.
Theorem LCIE_all m l : S (lp l) = pk (S m) -> cstOK (lp l) (lc l) = true -> LCIE l = true.
Proof.
  intros E HC. apply (LCIE_iff l); [cbn [pk] in E; lia | exact HC | exact (lciD_all m (lp l) E)].
Qed.
End lin3e73_lke.

Module lin3e84_gen.
Import lin3r_rules lin3r_round lin3k_phi lin3c3_marker lin3d16_comp lin3d16_seeds lin3d18_lock lin3d20_eA lin3d24_leftend lin3d25_comp lin3d25_train
 lin3d27_death lin3d28_dd lin3d38_level0 lin3m1_shed lin3e23_body lin3e23_end lin3e25_body lin3e25_sim lin3e57_ev lin3e57_fun lin3e65_tail
 lin3e65_const lin3e67_pre lin3e67_next lin3e70_next.
Section PinchG.
Variables (m : nat) (K1n : list nat) (tp tA : N).
Local Notation Q := (pk (S m)).
Local Notation p' := (pk (S m) - 1)%nat.
Local Notation gAn' := (lin3e67_next.gAn' m).
Hypothesis HK1 : Forall (le 2%nat) K1n.
Hypothesis Htp : (3 <= tp)%N.
Hypothesis HtA : (3 <= tA)%N.
Hypothesis PA : PreI K1n Q tA tA (eAk (S m)).
Hypothesis LBA : Z.of_N tp - Z.of_N tA = eBk (S m) - eAk (S m).
Hypothesis HzA : 0 <= Uout (pk (S m)) + zAk m.
Hypothesis HGs : Z.of_nat (tokB1 m - 2) <= Z.of_nat gAn' + Z.of_nat (6 * Lp p').
Definition GsP : nat := (gAn' + 6 * Lp p' - (tokB1 m - 2))%nat.
Lemma hP_val : Z.of_nat (6 * Lp p') = Hblank Q (eAk (S m)) 1 GsP.
Proof.
  pose proof (hA_valg m tp tA Htp HtA HzA) as E. unfold Hblank in *. unfold GsP. lia.
Qed.
Lemma Fin_far (q : nat) (Fb : nat) R : Fin R -> Fin (trainR (lin3d32_climb.hc q) (Dd *> [S0]^^Fb *> R)).
Proof.
  intros [X ->]. exists (trN (hcN q) (DdR ++ (S0, N.of_nat Fb) :: X)).
  rewrite far_den, Nat2N.id. reflexivity.
Qed.
Lemma second_part (Fb : nat) R : Fin R ->
  Barr0 (retS ([2%nat; N.to_nat tA] ++ K1n) ([S0]^^(6 * Lp p') *> trainR (lin3d32_climb.hc (p' - 1)) (Dd *> [S0]^^Fb *> R))) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (N.of_nat Fb) R.
Proof.
  intro HR.
  pose proof (Fin_far (p' - 1) Fb R HR) as HX.
  destruct (PA (6 * Lp p')%nat _ HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (sA_range (S m)) as [S1 S2]. destruct (U_eA (S m)) as [U1 U2].
  destruct (regimes (S m)) as (HT & _).
  pose proof (pk_ge (S m)) as HQ.
  destruct (child_comp1 Q (eAk (S m)) sf nf (sA (S m)) gf (6 * Lp p') GsP (ls 0inf (K1n ++ KA))
              (trainR (lin3d32_climb.hc (p' - 1)) (Dd *> [S0]^^Fb *> R))
              ltac:(lia) HsL HT (eA_mod4 (S m)) ltac:(lia) U1 ltac:(lia) (C1_at_sA (S m)) Eg hP_val) as (mm & Hm & R2).
  rewrite (Vreg_lin Q nf sf HsL) in Hm.
  assert (ES : Sc Q = eAk (S m) - dk (S m)) by (unfold eAk; lia).
  assert (EF : Fc Q = eBk (S m) + 3 * eAk (S m) - 24 - dk (S m)) by (unfold eBk; lia).
  assert (Etok : (3 + mm)%nat = N.to_nat tp).
  { rewrite ES, EF in Hm. clear - Hm EN LBA Htp. lia. }
  rewrite Etok in R2.
  unfold Start. rewrite !Nat2N.id.
  replace (S p') with Q by lia.
  change (ls 0inf (([2%nat; N.to_nat tp] ++ K1n) ++ KA)) with (ls 0inf ((2%nat :: N.to_nat tp :: K1n) ++ KA)).
  rewrite (ls_two 0inf 2 (N.to_nat tp) K1n KA).
  eapply progress_trans; [exact R1 | exact R2].
Qed.
Theorem pinch_gen (t : N) (e : Z) (G : nat) X : PreI K1n Q tA t e ->
  0 <= Uout p' + e - Kturn p' -> Kd p' <= e - Kturn p' -> Fin X ->
  Barr0 (retS ([2%nat; N.to_nat t] ++ K1n) ([S0]^^G *> X)) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (Z.to_N (e - Kturn p' - Kd p')) (mk6 *> [S0]^^G *> X).
Proof.
  intros PT H1 H2 HX.
  pose proof (pk_ge (S m)) as HQ.
  destruct (PT G X HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  assert (HR : Fin (mk6 *> [S0]^^G *> X)) by (apply Fin_app; apply Fin_pow; exact HX).
  pose proof (child_die p' sf e gf K1n nf (mk6 *> [S0]^^G *> X) ltac:(lia)
                ltac:(replace (S p') with Q by lia; exact HsL) HK1
                ltac:(replace (S p') with Q by lia; exact Eg) H1 H2) as R2.
  replace (S p') with Q in R2 by lia.
  rewrite (hc_p p' ltac:(lia)) in R2. cbn [trainR] in R2.
  assert (E2 : (S (mS sf nf) = N.to_nat tA - 2)%nat) by (unfold mS; lia).
  rewrite E2 in R2.
  pose proof (second_part (Z.to_nat (e - Kturn p' - Kd p')) (mk6 *> [S0]^^G *> X) HR) as R3.
  change (retS ([2%nat; N.to_nat tA] ++ K1n) ?v) with (retS (2%nat :: N.to_nat tA :: K1n) v) in R3.
  rewrite retS_two in R3.
  replace (N.of_nat (Z.to_nat (e - Kturn p' - Kd p'))) with (Z.to_N (e - Kturn p' - Kd p')) in R3 by lia.
  eapply progress_trans; [exact R1|].
  eapply progress_trans; [exact R2 | exact R3].
Qed.
Theorem pinch_gap (a : N) (e : Z) (G : nat) X : PreI K1n Q tA (a + 2) e ->
  0 <= Uout p' + e - Kturn p' -> Kd p' <= e - Kturn p' -> Fin X ->
  Barr0 (retS K1n ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (Z.to_N (e - Kturn p' - Kd p')) (mk6 *> [S0]^^G *> X).
Proof.
  intros PT H1 H2 HX.
  pose proof (pinch_gen (a + 2) e G X PT H1 H2 HX) as R.
  change (retS ([2%nat; N.to_nat (a + 2)] ++ K1n) ?v) with (retS (2%nat :: N.to_nat (a + 2) :: K1n) v) in R.
  rewrite retS_two in R.
  replace (N.to_nat (a + 2) - 2)%nat with (N.to_nat a) in R by lia.
  exact R.
Qed.
End PinchG.
End lin3e84_gen.
