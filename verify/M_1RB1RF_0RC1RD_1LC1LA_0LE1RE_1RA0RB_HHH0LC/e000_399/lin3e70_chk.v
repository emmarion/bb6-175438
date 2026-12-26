From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3d39_inst lin3d44_partial lin3e16_chk lin3m2_rcfg lin3m3_ovf lin3s2_train lin3s6_kd.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d24_leftend lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d28_dd lin3d38_level0 lin3e16_child lin3e19_cert lin3m2_ahalf lin3m2_reent lin3m3_reent lin3m3_beven lin3e0_fastphi lin3e23_body lin3e23_seq lin3e25_body lin3d18_frame lin3e55_even lin3e55_off lin3e55_chk lin3e65_child lin3e68_cert lin3e68_even lin3e70_pre lin3e70_child.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition isS {A} (o : option A) : bool := match o with Some _ => true | None => false end.
Record EWit := mkEW { ek0 : nat; ej1 : nat; ejw : nat; eq0 : nat; eQ : nat; es : N; ea1 : nat; em : nat; et2 : nat; ek0c : nat; ej : nat }.
Section Chk.
Variables (p : nat) (c : cst) (k : nat) (gA0 gB0 NA NB : Z) (W : EWit).
Local Open Scope Z_scope.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Local Notation M2 := (S (S p)).
Definition eE : Z := Z.of_N (GsF p c k gA0 gB0) - UoN (S p).
Definition mRE : Z := mRzF p eE.
Definition GBE : N := GBF p c k gA0 gB0 eE.
Definition e2E : Z := Z.of_N GBE - UoN p - lin3m2_rcfg.KturnF (p - 1).
Definition st3E (h : N) : Z := lin3s2_train.stepZ (UoN (p - 1)) (lin3d39_inst.cAN (p - 1)) (lin3s2_train.pw2 (p - 1)) e2E h.
Definition hME : N := Z.to_N (hMzF p e2E).
Definition st2E : Z :=
  lin3s2_train.stepZ (UoN M2) (lin3d39_inst.cAN M2) (lin3s2_train.pw2 M2) (cstepN (S p) eE (6 * LpF p)) hME.
Definition G2E : N := G1F p st2E.
Definition KdmE : Z := lin3s6_kd.KdC (p - 1).
Definition FbT (h : N) : N := Z.to_N (st3E h - KdmE).
Definition bevB (h : N) : bool :=
  Nat.leb 3 p && (0 <=? e2E + UoN (p - 1)) && (e2E <=? - TN (p - 1)) && Z.even e2E && (0 <=? st3E h + UoN (p - 1)) &&
  (KdmE <=? st3E h).
Definition aE : Z := aF M2 p G2E.
Definition hbE : N := Z.to_N (aE - 2).
Definition gsE (t : N) : Z := gF M2 p G2E (FbT (t - 2)).
Definition YzL : Z := YzF M2 p G2E (FbT hbE).
Definition evC : bool :=
  Nat.leb 3 p && Nat.leb 2 k && (0 <=? gA0) && (0 <=? gB0) && cstOK p c && affL p c k (gA0 - cUA c) (gB0 - cUB c) &&
  isS (reentChk (S p) (GsF p c k gA0 gB0) (6 * LpF p) hME) && (0 <=? mRE) &&
  (NB <=? WA p - cCA c - 3 * zA p c gA0 gB0 1) && (0 <=? eBpF p c k gA0 gB0 eE + cUB c) &&
  (0 <=? mmemZ (p - 1) e2E) && (NA <=? WB p - cCB c - 3 * zB p c gA0 gB0 0) && (5 <=? aE) &&
  bevB hbE.
Definition evT (t : N) : bool :=
  (3 <=? t)%N && bevB (t - 2) && offAllB M2 p (ek0 W) (ej1 W) (ejw W) G2E (FbT (t - 2)) &&
  ovfB M2 p G2E (FbT (t - 2)).
Definition chC : bool :=
  offAllB M2 p (ek0 W) (ej1 W) (ejw W) G2E (FbT hbE) && debB (2 * p + 4) && (0 <=? YzL) && (7 <=? FbT hbE)%N &&
  certWB (2 * p + 4) (Z.to_N YzL) (eq0 W) (eQ W) (es W) (ea1 W) (em W) (et2 W) (ek0c W) (ej W).
Definition roomE (t : N) : bool :=
  (Z.of_nat (debc (2 * p + 4)) + lin3e16_chk.U16c (2 * p + 4) 4 <=? gsE t) && (Z.of_nat (debc (2 * p + 4)) <=? gsE t).
Definition tpE15 : Z :=
  15 * (cO (4 * p + 11) 0 + Z.of_nat (debc (2 * p + 4)) + lin3e16_chk.U16c (2 * p + 4) 4 + 4 + lifeF M2 p G2E
        + Z.of_nat (lin3m3_ovf.cOvN (M2 + p + 3)) + KdmE - st3E 0 + 2)
  + UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4.
Definition N15E : Z :=
  UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4
  + 5 * (3 * cntE M2 p G2E + 3 * (Z.of_N (FbT hbE) - 4) + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 238).
Definition K1Z : list nat := [2%nat; (3 + Z.to_nat mRE)%nat] ++ dstk (map (mA p gAn gBn) (seq 0 k)).
Lemma isS_some {A} (o : option A) : isS o = true -> exists x, o = Some x.
Proof. destruct o as [x|]; [intros _; exists x; reflexivity | discriminate]. Qed.
Lemma st3E_aff h : st3E h = st3E 0 + Z.of_N h.
Proof. unfold st3E, lin3s2_train.stepZ. lia. Qed.
Lemma reentE_val e st : reentChk (S p) (GsF p c k gA0 gB0) (6 * LpF p) hME = Some (e, st) -> e = eE /\ st = st2E.
Proof. intro H. destruct (reentChk_val _ _ _ _ _ _ H) as [E1 E2]. split; [exact E1 | exact E2]. Qed.
Lemma KdmE_eq : KdmE = lin3m2_rcfg.KdF (p - 1).
Proof. unfold KdmE. apply lin3s6_kd.KdC_eq. Qed.
Lemma FbT_eq h : FbT h = Fb2F p (st3E h).
Proof. unfold FbT, Fb2F. rewrite KdmE_eq. reflexivity. Qed.
Lemma bevB_ok h : bevB h = true -> bevenChk p GBE h = Some (e2E, st3E h) /\ KdmE <= st3E h.
Proof.
  intro H. split.
  - unfold bevB in H. rewrite KdmE_eq in H. unfold bevenChk. cbv zeta.
    fold e2E. fold (st3E h). rewrite H. reflexivity.
  - unfold bevB in H. apply andb_prop in H as [_ H]. apply Z.leb_le in H. exact H.
Qed.
Lemma reentChk_pos P G H0 H1 e st : reentChk P G H0 H1 = Some (e, st) -> 0 <= st + UoN (S P).
Proof.
  unfold reentChk. cbv zeta. match goal with |- match ?x with _ => _ end = _ -> _ => destruct x end; [|discriminate].
  destruct (_ && _ && _)%bool eqn:Eb; [|discriminate]. intro E. injection E as _ <-.
  apply andb_prop in Eb as [_ Eb]. apply Z.leb_le in Eb. exact Eb.
Qed.
Lemma evC_facts : evC = true ->
  (3 <= p)%nat /\ (2 <= k)%nat /\ 0 <= gA0 /\ 0 <= gB0 /\ cstOK p c = true /\ affL p c k (gA0 - cUA c) (gB0 - cUB c) = true /\
  0 <= mRE /\ 0 <= eBpF p c k gA0 gB0 eE + cUB c /\ 0 <= mmemZ (p - 1) e2E /\
  5 <= aE /\ KdmE <= st3E hbE /\ 0 <= UoN M2 + st2E.
Proof.
  intro H. unfold evC in H. do 13 (apply andb_prop in H as [H ?]).
  repeat match goal with
  | Hx : Nat.leb _ _ = true |- _ => apply Nat.leb_le in Hx
  | Hx : Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
  end.
  match goal with Hx : isS (reentChk _ _ _ _) = true |- _ => apply isS_some in Hx; destruct Hx as [[e' st2] R2] end.
  destruct (reentE_val _ _ R2) as [_ Es1]. subst st2.
  pose proof (reentChk_pos _ _ _ _ _ _ R2) as HS.
  match goal with Hx : bevB _ = true |- _ => destruct (bevB_ok _ Hx) as [_ HKd] end.
  repeat split; try assumption. lia.
Qed.
Variables (KAc KBc : list nat).
Hypothesis HKA : Forall (le 2%nat) KAc.
Hypothesis HKB : Forall (le 2%nat) KBc.
Hypothesis MA : MemoAf p KAc KBc gAn (Z.to_nat NA).
Hypothesis MB : MemoBf p KAc KBc gAn gBn (Z.to_nat NB).
Theorem memo_stepE (t : N) (G : nat) X : evC = true -> evT t = true -> Fin X ->
  Barr0 (retS ([2%nat; N.to_nat t] ++ K1Z ++ KAc) ([S0]^^G *> X)) -[tm]->+
  cfgR (ls 0inf (K1Z ++ KAc ++ KA)) 2 (enc (phiO M2 (lin3d44_partial.fresh M2)))
    (tc t1 *> [S0]^^(N.to_nat G2E) *> trainR (lin3d32_climb.hc (p - 1))
       (Dd *> [S0]^^(N.to_nat (FbT hbE)) *> WOv (2 * p + 5) *> [S0]^^(Z.to_nat (gsE t)) *> mk6 *> [S0]^^G *> X)).
Proof.
  intros HC0 HT HX. unfold evC in HC0. unfold evT in HT.
  do 13 (apply andb_prop in HC0 as [HC0 ?]). do 3 (apply andb_prop in HT as [HT ?]).
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  end.
  match goal with H : cstOK _ _ = true |- _ => rename H into HC end.
  match goal with H : affL _ _ _ _ _ = true |- _ => rename H into HL end.
  match goal with H : isS (reentChk _ _ _ _) = true |- _ => apply isS_some in H; destruct H as [[e' st2] R2] end.
  match goal with H : bevB hbE = true |- _ => destruct (bevB_ok _ H) as [BEb Hst3b] end.
  match goal with H : bevB (t - 2) = true |- _ => destruct (bevB_ok _ H) as [BEa Hst3a] end.
  match goal with H : offAllB _ _ _ _ _ _ _ = true |- _ => rename H into HoA end.
  match goal with H : ovfB _ _ _ _ = true |- _ => rename H into HovA end.
  rename HC0 into Hp3.
  match goal with H : (2 <= k)%nat |- _ => rename H into Hk2 end.
  match goal with H : 0 <= gA0 |- _ => rename H into HgA end.
  match goal with H : 0 <= gB0 |- _ => rename H into HgB end.
  match goal with H : 0 <= mRE |- _ => rename H into HmR0 end.
  match goal with H : 0 <= mmemZ _ _ |- _ => rename H into Hmm0 end.
  match goal with H : 0 <= eBpF _ _ _ _ _ _ + _ |- _ => rename H into HeBp end.
  match goal with H : 5 <= aE |- _ => rename H into Ha5 end.
  match goal with H : NB <= _ |- _ => rename H into HNB end.
  match goal with H : NA <= _ |- _ => rename H into HNA end.
  destruct (reentE_val _ _ R2) as [Ee1 Es1]. subst e' st2.
  assert (Hp1 : (1 <= p)%nat) by lia.
  assert (HAffB : forall i, (i < k)%nat -> affOK p c gA0 gB0 i = true).
  { intros i Hi. exact (affL_ok p c gA0 gB0 Hp1 k O HL i ltac:(lia)). }
  pose proof (z_eq p c gA0 gB0 Hp1 HgA HgB HC k HAffB) as HZ.
  destruct (cstOK_ok p c Hp1 HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  assert (EmR : mRe (S p) eE (6 * Lp p) = Z.to_nat mRE).
  { unfold mRe, mRE, mRzF. rewrite (phiONW2_fresh (S p)) by lia. rewrite (mReN_eq (S p) eE (6 * LpF p)) by lia.
    rewrite LpF_eq, LpN_nat6. reflexivity. }
  destruct (HZ k (le_n k)) as [Ek _].
  destruct (affOK_ok p c gA0 gB0 (k - 1)%nat (HAffB (k - 1)%nat ltac:(lia))) as ((_ & _ & _ & A4) & (B1' & B2' & B3' & _) & _).
  replace (S (k - 1)) with k in A4 by lia.
  destruct (HZ (k - 1)%nat ltac:(lia)) as [_ Ekb].
  assert (EstB : stepm p (eB p gAn gBn (k - 1)) (S (Z.to_nat mRE)) = eBpF p c k gA0 gB0 eE).
  { rewrite stepm_eq, Ekb, ECB. unfold eBpF, WB, muZ. fold mRE. lia. }
  pose proof (memo_prefixE p Hp3 KAc KBc gAn gBn (Z.to_nat NA) (Z.to_nat NB) HKA HKB k Hk2 MA MB
                (GsF p c k gA0 gB0) eE GBE) as HE.
  cbv zeta in HE. unfold ReCfg, K1E, lin3e55_even.LA in HE. rewrite EmR in HE.
  assert (EL : ls (ls 0inf (dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ KA)) [2%nat; (3 + Z.to_nat mRE)%nat] =
               ls 0inf (K1Z ++ KAc ++ KA)).
  { unfold K1Z. rewrite <- ls_app', <- app_assoc. reflexivity. }
  unfold K1Z.
  specialize (HE ltac:(intros i Hi; destruct (HZ i ltac:(lia)) as [E1 _]; destruct (HZ (S i) ltac:(lia)) as [E2 _];
                        destruct (affOK_ok p c gA0 gB0 i (HAffB i Hi)) as ((A1 & A2 & A3 & A4') & _);
                        unfold mOK; rewrite <- eA_S, E1, E2, ETA, EUA; auto)).
  specialize (HE ltac:(rewrite EUA, Ek; unfold GsF; lia)).
  assert (HNB' : (Z.to_nat NB <= HB p gAn gBn 0)%nat).
  { unfold HB, mA.
    destruct (HZ 1%nat ltac:(lia)) as [E1 _].
    destruct (affOK_ok p c gA0 gB0 O (HAffB O ltac:(lia))) as (_ & _ & _ & A5 & _).
    pose proof (mmem_S (S p) (eA p gAn gBn 1)) as HM. rewrite E1, ECA in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * S p + 3)) with (WA p) in HM. specialize (HM A5). rewrite E1. lia. }
  specialize (HE HNB').
  specialize (HE ltac:(intros i Hi; destruct (HZ i ltac:(lia)) as [_ E1]; destruct (HZ (S i) ltac:(lia)) as [_ E2];
                        destruct (affOK_ok p c gA0 gB0 i (HAffB i ltac:(lia))) as (_ & (A1 & A2 & A3 & A4') & _);
                        unfold mOK; rewrite <- eB_S, E1, E2, ETB, EUB; auto)).
  specialize (HE ltac:(unfold mOK; rewrite EstB, Ekb, ETB, EUB; repeat split; try assumption; lia)).
  specialize (HE ltac:(rewrite EstB, EUB; unfold GBE, GBF; lia)).
  assert (HNA' : (Z.to_nat NA <= HA p gAn gBn 0)%nat).
  { unfold HA, mB. destruct (HZ O ltac:(lia)) as [_ E0].
    destruct (affOK_ok p c gA0 gB0 O (HAffB O ltac:(lia))) as (_ & _ & A5 & _).
    pose proof (mmem_S p (eB p gAn gBn 0)) as HM. rewrite E0, ECB in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * p + 3)) with (WB p) in HM. specialize (HM A5). rewrite E0. lia. }
  specialize (HE HNA').
  specialize (HE (N.to_nat t) e2E (st3E (t - 2)) (st3E hbE) st2E aE (Z.to_nat (gsE t)) G X HX ltac:(lia)).
  replace (N.of_nat (N.to_nat t - 2)) with (t - 2)%N in HE by lia.
  specialize (HE BEa).
  assert (EhM : N.of_nat (S (lin3s2_train.mmem (p - 1) e2E)) = hME).
  { unfold hME, hMzF. rewrite <- (mmemZ_eq (p - 1) e2E) by lia. lia. }
  rewrite EhM, <- LpF_eq in HE. specialize (HE R2).
  pose proof (offOvf_ok M2 p _ _ _ G2E (FbT (t - 2)) HoA HovA) as HO.
  replace (M2 + p + 3)%nat with (2 * p + 5)%nat in HO by (clear; lia).
  change (gF M2 p G2E (FbT (t - 2))) with (gsE t) in HO. change (aF M2 p G2E) with aE in HO.
  unfold G2E at 1, G1F in HO. rewrite FbT_eq in HO. unfold Fb2F in HO.
  rewrite UoN_eq, lin3m2_rcfg.KdF_eq in HO.
  specialize (HE HO Ha5 BEb).
  rewrite !EL in HE.
  rewrite FbT_eq. unfold G2E, G1F, Fb2F. rewrite UoN_eq, lin3m2_rcfg.KdF_eq, !Z_N_nat.
  exact HE.
Qed.
Theorem pre_childE (t : N) (G : nat) X : evC = true -> evT t = true -> chC = true -> roomE t = true -> Fin X ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    15 * (UO (4 * p + 11) t1 (N.to_nat sf) - cO (4 * p + 11) 0) = UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4 /\
    15 * (Z.of_nat gf - UO (4 * p + 11) t1 (N.to_nat sf)) = 15 * Z.of_N t - tpE15 /\
    15 * (Z.of_nat nf + 3 * Z.of_N sf) = N15E /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ K1Z ++ KAc) ([S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (K1Z ++ KAc ++ KA)) nf (enc (phiO (4 * p + 11) (N.to_nat sf))) (tc t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros HC0 HT HCh HRm HX.
  pose proof (memo_stepE t G X HC0 HT HX) as R1.
  unfold chC in HCh. do 4 (apply andb_prop in HCh as [HCh ?]).
  unfold roomE in HRm. apply andb_prop in HRm as [HR1 HR2].
  apply Z.leb_le in HR1, HR2. rewrite lin3e16_chk.U16c_eq in HR1. change (Z.of_nat 4) with 4 in HR1.
  match goal with H : debB _ = true |- _ => rename H into Hdeb end.
  match goal with H : certWB _ _ _ _ _ _ _ _ _ _ = true |- _ => rename H into HCt end.
  match goal with H : (0 <=? YzL) = true |- _ => apply Z.leb_le in H; rename H into HY0 end.
  match goal with H : (7 <=? _)%N = true |- _ => apply N.leb_le in H; rename H into HF7 end.
  assert (EP : (M2 + p + 2 = 2 * p + 4)%nat) by lia.
  pose proof (off_childUN M2 p (ek0 W) (ej1 W) (ejw W) G2E (FbT hbE) (eq0 W) (eQ W) (es W) (ea1 W) (em W) (et2 W) (ek0c W) (ej W)
                (Z.to_nat (gsE t)) 0inf (K1Z ++ KAc ++ KA) (mk6 *> [S0]^^G *> X) HCh) as HC2.
  cbv zeta in HC2. rewrite EP in HC2. fold YzL in HC2.
  destruct (HC2 Hdeb HY0 HF7 HCt ltac:(lia) ltac:(lia)) as (sf & nf & gf & HsL & EU & EN & Egf & R2).
  replace (2 * (2 * p + 4) + 3)%nat with (4 * p + 11)%nat in * by lia.
  replace (S (2 * p + 4)) with (2 * p + 5)%nat in * by lia.
  exists sf, nf, gf. split; [exact HsL|].
  assert (EU' : 15 * (UO (4 * p + 11) t1 (N.to_nat sf) - cO (4 * p + 11) 0) = UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4).
  { rewrite EU. f_equal. lia. }
  split; [exact EU'|]. split; [|split].
  -
    unfold evT in HT. do 3 (apply andb_prop in HT as [HT ?]). apply N.leb_le in HT.
    match goal with H : bevB (t - 2) = true |- _ => destruct (bevB_ok _ H) as [BEa Hst3a] end.
    assert (Eg : Z.of_nat (Z.to_nat (gsE t)) = gsE t) by lia. rewrite Eg in Egf.
    unfold gsE, gF, FbT in Egf. rewrite Z2N.id in Egf by lia. rewrite (st3E_aff (t - 2)) in Egf.
    unfold tpE15. rewrite lin3e16_chk.U16c_eq. change (Z.of_nat 4) with 4.
    set (UU := UO (4 * p + 11) t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4) in *.
    set (LF := lifeF M2 p G2E) in *. set (S0 := st3E 0) in *. set (KD := KdmE) in *.
    clearbody UU RR LF S0 KD. clear - Egf EU' HT. lia.
  - unfold N15E.
    set (UU := UO (4 * p + 11) t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4) in *.
    set (FFv := FF (2 * p + 4)) in *. set (ne := cntE M2 p G2E) in *.
    clearbody UU RR FFv ne. clear - EU' EN. lia.
  - eapply progress_trans; [exact R1|]. exact R2.
Qed.
End Chk.
