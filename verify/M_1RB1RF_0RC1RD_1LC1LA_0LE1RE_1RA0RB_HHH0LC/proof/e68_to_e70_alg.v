(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb
 d27_to_s14_ffast e0_to_e0_fastphi e12_to_e12_place e15_to_e17_bval e19_to_e29_pass e22_aend_to_aend e22_to_e57_ev e25_to_e67_next
 e31_cert_to_cert e9_to_e16_pi r_to_t_count.
From L3 Require lin3e55_chk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e70_chk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d24_leftend lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d28_dd
 lin3d38_level0 lin3e16_child lin3e19_cert lin3m2_ahalf lin3m2_reent lin3m3_reent lin3m3_beven lin3e0_fastphi lin3e23_body lin3e23_seq lin3e25_body
 lin3d18_frame lin3e55_even lin3e55_off lin3e55_chk lin3e65_child lin3e31_cert lin3e70_pre.
Section Chk.
Variables (p : nat) (c : cst) (k : nat) (gA0 gB0 NA NB : Z).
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
Definition YzL : Z := YF M2 p G2E (FbT hbE) + 2.
(* The counter stop and the two table columns use the same affine
   walks and the same reentry, at the gap determined by this level. *)
Definition evC : Prop :=
  (3 <= p)%nat /\ (2 <= k)%nat /\ 0 <= gA0 /\ 0 <= gB0 /\ cstOK p c = true /\
  affineTo p c gA0 gB0 k /\ 0 <= mRE /\
  0 <= eBpF p c k gA0 gB0 eE + cUB c /\ 0 <= mmemZ (p - 1) e2E /\
  NB <= WA p - cCA c - 3 * zA p c gA0 gB0 1 /\ NA <= WB p - cCB c - 3 * zB p c gA0 gB0 0 /\
  reentChk (S p) (GsF p c k gA0 gB0) (6 * LpF p) hME = Some (eE, st2E) /\
  5 <= aE /\ bevB hbE = true.
Definition evT (t : N) : Prop :=
  (3 <= t)%N /\ bevB (t - 2) = true /\ ovfB M2 p G2E (FbT (t - 2)) = true /\
  arrivesF M2 p G2E (FbT (t - 2)).
Definition chC : Prop :=
  debB (2 * p + 4) = true /\ 0 <= YzL /\ (7 <= FbT hbE)%N /\
  arrivesF M2 p G2E (FbT hbE) /\
  child_at (2 * p + 4) (Z.to_N YzL).
Definition roomE (t : N) : Prop :=
  Z.of_nat (debc (2 * p + 4)) + lin3e16_chk.U16c (2 * p + 4) 4 <= gsE t /\
  Z.of_nat (debc (2 * p + 4)) <= gsE t.
Definition N15E : Z :=
  UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4
  + 5 * (3 * cntE M2 p G2E + 3 * (Z.of_N (FbT hbE) - 4) + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 238).
Definition K1Z : list nat := [2%nat; (3 + Z.to_nat mRE)%nat] ++ dstk (map (mA p gAn gBn) (seq 0 k)).
Lemma st3E_aff h : st3E h = st3E 0 + Z.of_N h.
Proof. unfold st3E, lin3s2_train.stepZ. lia. Qed.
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
Variables (KAc KBc : list nat).
Hypothesis HKA : Forall (le 2%nat) KAc.
Hypothesis HKB : Forall (le 2%nat) KBc.
Hypothesis MA : MemoAf p KAc KBc gAn (Z.to_nat NA).
Hypothesis MB : MemoBf p KAc KBc gAn gBn (Z.to_nat NB).
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e0_fastphi.LpF.
Theorem memo_stepE (t : N) (G : nat) X : evC -> evT t -> Fin X ->
  Barr0 (retS ([2%nat; N.to_nat t] ++ K1Z ++ KAc) ([S0]^^G *> X)) -[tm]->+
  cfgR (ls 0inf (K1Z ++ KAc ++ KA)) 2 (enc (phiO M2 (lin3d44_partial.fresh M2)))
    (tc t1 *> [S0]^^(N.to_nat G2E) *> trainR (lin3d32_climb.hc (p - 1))
       (Dd *> [S0]^^(N.to_nat (FbT hbE)) *> WOv (2 * p + 5) *> [S0]^^(Z.to_nat (gsE t)) *> mk6 *> [S0]^^G *> X)).
Proof.
  intros (Hp3 & Hk2 & HgA & HgB & HC & HL & HmR0 & HeBp & Hmm0 & HNB & HNA & R2 & Ha5 & Hb)
    (Ht & Ha & HovA & HoA) HX.
  destruct (bevB_ok _ Hb) as [BEb Hst3b]. destruct (bevB_ok _ Ha) as [BEa Hst3a].
  destruct (affine_facts p c k gA0 gB0 NA NB eE Hp3 Hk2 HgA HgB HC HL HNB HNA HmR0 HeBp) as
    (EmR & HAm & HGs & _ & HNB' & HBm & HBs & HGB & HNA').
  fold mRE in EmR.
  pose proof (memo_prefixE p Hp3 KAc KBc gAn gBn (Z.to_nat NA) (Z.to_nat NB) HKA HKB k Hk2 MA MB
                (GsF p c k gA0 gB0) eE GBE) as HE.
  cbv zeta in HE. unfold ReCfg, K1E, lin3e55_even.LA in HE. rewrite EmR in HE.
  assert (EL : ls (ls 0inf (dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ KA)) [2%nat; (3 + Z.to_nat mRE)%nat] =
               ls 0inf (K1Z ++ KAc ++ KA)).
  { unfold K1Z. rewrite <- ls_app', <- app_assoc. reflexivity. }
  unfold K1Z.
  specialize (HE HAm HGs HNB' HBm HBs HGB HNA').
  specialize (HE (N.to_nat t) e2E (st3E (t - 2)) (st3E hbE) st2E aE (Z.to_nat (gsE t)) G X HX ltac:(lia)).
  replace (N.of_nat (N.to_nat t - 2)) with (t - 2)%N in HE by lia.
  specialize (HE BEa).
  assert (EhM : N.of_nat (S (lin3s2_train.mmem (p - 1) e2E)) = hME).
  { unfold hME, hMzF. rewrite <- (mmemZ_eq (p - 1) e2E) by lia. clear - Hmm0;lia. }
  rewrite EhM, <- LpF_eq in HE. specialize (HE R2).
  pose proof (offOvf_ok M2 p G2E (FbT (t - 2)) HoA HovA) as HO.
  replace (M2 + p + 3)%nat with (2 * p + 5)%nat in HO by (clear; lia).
  change (gF M2 p G2E (FbT (t - 2))) with (gsE t) in HO. change (aF M2 p G2E) with aE in HO.
  unfold G2E at 1, G1F in HO. rewrite FbT_eq in HO. unfold Fb2F in HO.
  rewrite UoN_eq, lin3m2_rcfg.KdF_eq in HO.
  specialize (HE HO Ha5 BEb).
  rewrite !EL in HE.
  rewrite FbT_eq. unfold G2E, G1F, Fb2F. rewrite UoN_eq, lin3m2_rcfg.KdF_eq, !Z_N_nat.
  exact HE.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e0_fastphi.LpF.
Theorem pre_childE (t : N) e (G : nat) X : evC -> evT t -> chC -> roomE t -> Fin X -> lin3e67_pre.child_offset p YzL e ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    Z.of_nat gf - UO (4*p+11) t1 (N.to_nat sf) + (Z.of_nat nf + 3 * Z.of_N sf + 6) = Z.of_N t + e /\
    15 * (Z.of_nat nf + 3 * Z.of_N sf) = N15E /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ K1Z ++ KAc) ([S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (K1Z ++ KAc ++ KA)) nf (enc (phiO (4 * p + 11) (N.to_nat sf))) (tc t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros HC0 HT HCh HRm HX Cost.
  pose proof (memo_stepE t G X HC0 HT HX) as R1.
  destruct HCh as (Hdeb & HY0 & HF7 & Hit & HCt).
  destruct HRm as [HR1 HR2]. rewrite lin3e16_chk.U16c_eq in HR1. change (Z.of_nat 4) with 4 in HR1.
  unfold arrivesF in Hit.
  replace (M2 + p + 3)%nat with (2*p+5)%nat in Hit by (clear;lia).
  assert (Pass : Z.of_nat (Z.to_nat (gsE t)) =
    lin3e67_pre.after_pass p (EvEF M2 p G2E) (cntE M2 p G2E) (FbT hbE) (Z.of_N t)).
  { destruct HT as (HT & BE & _). destruct (bevB_ok _ BE) as [_ Hst3a].
    destruct HC0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ha & HB).
    destruct (bevB_ok _ HB) as [_ Hst3b].
    rewrite Z2Nat.id by lia. unfold lin3e67_pre.after_pass, gsE, gF, FbT. rewrite !Z2N.id by lia.
    rewrite (st3E_aff (t-2)), (st3E_aff hbE).
    unfold hbE. rewrite Z2N.id by lia.
    unfold lifeF, aE, aF, cntE. cbv zeta.
    replace (M2+p+3)%nat with (2*p+5)%nat by (clear;lia). clear - HT;lia. }
  destruct (lin3e67_pre.registerE_child p (FbT hbE) _ _ (Z.of_N t) e (Z.to_nat (gsE t)) 0inf
    (K1Z ++ KAc ++ KA) (mk6 *> [S0]^^G *> X) _
    (Hit _ _) Hdeb HY0 HF7 HCt Cost Pass ltac:(lia) ltac:(lia))
    as (sf & nf & gf & HsL & Gap & EN & R2).
  exists sf,nf,gf. split; [exact HsL|]. split; [exact Gap|]. split; [exact EN|].
  eapply progress_trans; [exact R1|]. exact R2.
Qed.
End Chk.
End lin3e70_chk.
