From L3 Require Import b2_to_d1_level2 d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi e1b_to_e1b_sim8
 e22_to_e57_ev r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3e19_cert lin3e55_off.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d28_dd lin3d24_leftend lin3m2_reent
 lin3m3_reent lin3m3_beven lin3e0_fastphi lin3e19_cert lin3e23_body lin3e23_seq lin3e25_body lin3e55_even lin3e55_off.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Record EvOut := mkOut { oe : Z; ost1 : Z; oa1 : Z; og1 : Z; oe2 : Z; ost3 : Z; ost2 : Z }.
Record EvWin := mkWin { k0a : nat; j1a : nat; jwa : nat; k0b : nat; j1b : nat; jwb : nat; jpp : nat }.
Lemma reentChk_val P G H0 H1 e st : reentChk P G H0 H1 = Some (e, st) ->
  e = (Z.of_N G - UoN P)%Z /\
  st = lin3s2_train.stepZ (UoN (S P)) (lin3d39_inst.cAN (S P)) (lin3s2_train.pw2 (S P)) (cstepN P (Z.of_N G - UoN P) H0) H1.
Proof.
  unfold reentChk. cbv zeta. match goal with |- match ?x with _ => _ end = _ -> _ => destruct x end; [|discriminate].
  destruct (_ && _ && _)%bool; [|discriminate]. intro H. injection H as <- <-. split; reflexivity.
Qed.
Section Chk.
Variables (p : nat) (c : cst) (k : nat) (gA0 gB0 : Z) (Fb : N) (NA NB : Z) (W : EvWin).
Local Open Scope Z_scope.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Definition GsF : N := Z.to_N (cUA c + zA p c gA0 gB0 k).
Definition G1F (st : Z) : N := Z.to_N (UoN (S (S p)) + st).
Definition mRzF (e : Z) : Z := mReN (S p) (lin3e1b_fastphi2.phiONW2 (S p) (2 * LpF (S p) - 2)) e (6 * LpF p).
Definition eBpF (e : Z) : Z := 4 * zB p c gA0 gB0 (k - 1) + ((mRzF e + 1) - WB p) + cCB c.
Definition GBF (e : Z) : N := Z.to_N (cUB c + eBpF e).
Definition hMzF (e2 : Z) : Z := mmemZ (p - 1) e2 + 1.
Definition Fb2F (st3 : Z) : N := Z.to_N (st3 - lin3m2_rcfg.KdF (p - 1)).
Definition ccF : nat := debc (2 * p + 3).
Definition evenChk : option EvOut :=
  if negb (Nat.leb 3 p && Nat.leb 2 k && (0 <=? gA0) && (0 <=? gB0) && cstOK p c &&
           affL p c k (gA0 - cUA c) (gB0 - cUB c)) then None else
  match reentChk (S p) GsF (6 * LpF p) (6 * LpF (p - 1)) with None => None | Some (e, st1) =>
  if negb (offAllB (S (S p)) (p - 1) (k0a W) (j1a W) (jwa W) (G1F st1) Fb && ovfB (S (S p)) (p - 1) (G1F st1) Fb &&
           (5 <=? aF (S (S p)) (p - 1) (G1F st1)) && (0 <=? mRzF e) && (NB <=? WA p - cCA c - 3 * zA p c gA0 gB0 1) &&
           (0 <=? eBpF e + cUB c)) then None else
  match bevenChk p (GBF e) (Z.to_N (aF (S (S p)) (p - 1) (G1F st1) - 2)) with None => None | Some (e2, st3) =>
  if negb ((0 <=? mmemZ (p - 1) e2) && (NA <=? WB p - cCB c - 3 * zB p c gA0 gB0 0)) then None else
  match reentChk (S p) GsF (6 * LpF p) (Z.to_N (hMzF e2)) with None => None | Some (e', st2) =>
  if (e' =? e) && offAllB (S (S p)) p (k0b W) (j1b W) (jwb W) (G1F st2) (Fb2F st3) &&
     passB (S (S p)) p (jpp W) (G1F st2) (Fb2F st3) && debB (2 * p + 3) &&
     (Z.of_nat ccF <=? gF (S (S p)) (p - 1) (G1F st1) Fb)
  then Some (mkOut e st1 (aF (S (S p)) (p - 1) (G1F st1)) (gF (S (S p)) (p - 1) (G1F st1) Fb) e2 st3 st2) else None
  end end end.
Definition LAZ (KAc : list nat) : side := ls 0inf (dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ KA).
Definition StopZ (KAc : list nat) (R : side) : Q * tape :=
  cfgR (LAZ KAc) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(Z.to_nat (cUA c + zA p c gA0 gB0 k)) *>
     trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Definition EvEndZ (KAc : list nat) (o : EvOut) (R : side) : Q * tape :=
  cfgR (ls (ls (LAZ KAc) [2; 3 + Z.to_nat (mRzF (oe o))])%nat (toksF (S (S p)) p (G1F (ost2 o)) (Fb2F (ost3 o))))
    2 (enc (phiO (2 * p + 3) (2 * Lp (2 * p + 3) - 2))) ([S0]^^(Z.to_nat (og1 o) - ccF) *> R).
Theorem evenChk_ok KAc KBc o R : evenChk = Some o -> Forall (le 2%nat) KAc -> Forall (le 2%nat) KBc ->
  MemoAf p KAc KBc gAn (Z.to_nat NA) -> MemoBf p KAc KBc gAn gBn (Z.to_nat NB) -> Fin R ->
  StopZ KAc R -[tm]->+ EvEndZ KAc o R.
Proof.
  unfold evenChk. intros H HKA HKB MA MB HR.
  destruct (Nat.leb 3 p && Nat.leb 2 k && (0 <=? gA0) && (0 <=? gB0) && cstOK p c &&
            affL p c k (gA0 - cUA c) (gB0 - cUB c))%bool eqn:B0; cbn [negb] in H; [|discriminate].
  destruct (reentChk (S p) GsF (6 * LpF p) (6 * LpF (p - 1))) as [[e st1]|] eqn:R1; [|discriminate].
  destruct (offAllB (S (S p)) (p - 1) (k0a W) (j1a W) (jwa W) (G1F st1) Fb && ovfB (S (S p)) (p - 1) (G1F st1) Fb &&
           (5 <=? aF (S (S p)) (p - 1) (G1F st1)) && (0 <=? mRzF e) && (NB <=? WA p - cCA c - 3 * zA p c gA0 gB0 1) &&
           (0 <=? eBpF e + cUB c))%bool eqn:B1; cbn [negb] in H; [|discriminate].
  destruct (bevenChk p (GBF e) (Z.to_N (aF (S (S p)) (p - 1) (G1F st1) - 2))) as [[e2 st3]|] eqn:BE; [|discriminate].
  destruct ((0 <=? mmemZ (p - 1) e2) && (NA <=? WB p - cCB c - 3 * zB p c gA0 gB0 0))%bool eqn:B2; cbn [negb] in H; [|discriminate].
  destruct (reentChk (S p) GsF (6 * LpF p) (Z.to_N (hMzF e2))) as [[e' st2]|] eqn:R2; [|discriminate].
  destruct ((e' =? e) && offAllB (S (S p)) p (k0b W) (j1b W) (jwb W) (G1F st2) (Fb2F st3) &&
     passB (S (S p)) p (jpp W) (G1F st2) (Fb2F st3) && debB (2 * p + 3) &&
     (Z.of_nat ccF <=? gF (S (S p)) (p - 1) (G1F st1) Fb))%bool eqn:B3; [|discriminate].
  injection H as <-. unfold EvEndZ. cbn [oe ost1 oa1 og1 oe2 ost3 ost2].
  set (a1 := aF (S (S p)) (p - 1) (G1F st1)) in *. set (g1 := gF (S (S p)) (p - 1) (G1F st1) Fb) in *.
  apply andb_prop in B0 as [B0 HL]. apply andb_prop in B0 as [B0 HC]. apply andb_prop in B0 as [B0 HgB].
  apply andb_prop in B0 as [B0 HgA]. apply andb_prop in B0 as [Hp3 Hk2].
  apply andb_prop in B1 as [B1 HeBp]. apply andb_prop in B1 as [B1 HNB]. apply andb_prop in B1 as [B1 HmR0].
  apply andb_prop in B1 as [B1 Ha5]. apply andb_prop in B1 as [HoA HovA].
  apply andb_prop in B2 as [Hmm0 HNA].
  apply andb_prop in B3 as [B3 Hcc]. apply andb_prop in B3 as [B3 Hdeb]. apply andb_prop in B3 as [B3 HpB].
  apply andb_prop in B3 as [Hee HoB].
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  end.
  subst e'. fold a1 in Ha5. fold g1 in Hcc.
  assert (Hp1 : (1 <= p)%nat) by lia.
  assert (HAffB : forall i, (i < k)%nat -> affOK p c gA0 gB0 i = true).
  { intros i Hi. exact (affL_ok p c gA0 gB0 Hp1 k O HL i ltac:(lia)). }
  pose proof (z_eq p c gA0 gB0 Hp1 HgA HgB HC k HAffB) as HZ.
  destruct (cstOK_ok p c Hp1 HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  assert (EmR : mRe (S p) e (6 * Lp p) = Z.to_nat (mRzF e)).
  { unfold mRe, mRzF. rewrite (phiONW2_fresh (S p)) by lia. rewrite (mReN_eq (S p) e (6 * LpF p)) by lia.
    rewrite LpF_eq, LpN_nat6. reflexivity. }
  destruct (HZ k (le_n k)) as [Ek _].
  destruct (affOK_ok p c gA0 gB0 (k - 1)%nat (HAffB (k - 1)%nat ltac:(lia))) as ((_ & _ & _ & A4) & (B1' & B2' & B3' & _) & _).
  replace (S (k - 1)) with k in A4 by lia.
  destruct (HZ (k - 1)%nat ltac:(lia)) as [_ Ekb].
  assert (EstB : stepm p (eB p gAn gBn (k - 1)) (S (Z.to_nat (mRzF e))) = eBpF e).
  { rewrite stepm_eq, Ekb, ECB. unfold eBpF, WB, muZ. lia. }
  pose proof (even_stop p ltac:(lia) KAc KBc gAn gBn (Z.to_nat NA) (Z.to_nat NB) HKA HKB k ltac:(lia)
                GsF Fb e st1 st2 a1 (Z.to_nat g1) (GBF e) e2 st3 ccF
                (toksF (S (S p)) p (G1F st2) (Fb2F st3))) as HE.
  cbv zeta in HE. rewrite EmR in HE. unfold StopCfg, EvenEnd, LA in HE. rewrite EmR in HE.
  rewrite EUA, Ek in HE.
  apply HE; clear HE; try assumption.
  -
    intros i Hi. destruct (HZ i ltac:(lia)) as [E1 _]. destruct (HZ (S i) ltac:(lia)) as [E2 _].
    destruct (affOK_ok p c gA0 gB0 i (HAffB i Hi)) as ((A1 & A2 & A3 & A4') & _).
    unfold mOK. rewrite <- eA_S, E1, E2, ETA, EUA. auto.
  - unfold GsF. lia.
  - rewrite <- !LpF_eq. exact R1.
  - pose proof (offOvf_ok (S (S p)) (p - 1) _ _ _ (G1F st1) Fb HoA HovA) as HO.
    replace (p - 1 - 1)%nat with (p - 2)%nat in HO by lia.
    replace (S (S p) + (p - 1) + 3)%nat with (2 * p + 4)%nat in HO by lia.
    rewrite <- UoN_eq. exact HO.
  -
    assert (Es : seq 0 (k - 1) = O :: seq 1 (k - 2)).
    { destruct k as [|[|k']]; try lia. cbn [Nat.sub seq]. rewrite Nat.sub_0_r. reflexivity. }
    rewrite Es. cbn [map app hd]. unfold HB, mA.
    destruct (HZ 1%nat ltac:(lia)) as [E1 _].
    destruct (affOK_ok p c gA0 gB0 O (HAffB O ltac:(lia))) as (_ & _ & _ & A5 & _).
    pose proof (mmem_S (S p) (eA p gAn gBn 1)) as HM. rewrite E1, ECA in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * S p + 3)) with (WA p) in HM. specialize (HM A5). rewrite E1. lia.
  -
    intros i Hi. destruct (HZ i ltac:(lia)) as [_ E1]. destruct (HZ (S i) ltac:(lia)) as [_ E2].
    destruct (affOK_ok p c gA0 gB0 i (HAffB i ltac:(lia))) as (_ & (A1 & A2 & A3 & A4') & _).
    unfold mOK. rewrite <- eB_S, E1, E2, ETB, EUB. auto.
  -
    unfold mOK. rewrite EstB, Ekb, ETB, EUB. repeat split; try assumption; lia.
  - rewrite EstB, EUB. unfold GBF. lia.
  -
    unfold HA, mB. destruct (HZ O ltac:(lia)) as [_ E0].
    destruct (affOK_ok p c gA0 gB0 O (HAffB O ltac:(lia))) as (_ & _ & A5 & _).
    pose proof (mmem_S p (eB p gAn gBn 0)) as HM. rewrite E0, ECB in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * p + 3)) with (WB p) in HM. specialize (HM A5). rewrite E0. lia.
  -
    rewrite <- LpF_eq.
    replace (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) with (Z.to_N (hMzF e2)); [exact R2|].
    unfold hMzF. rewrite <- (mmemZ_eq (p - 1) e2) by lia. lia.
  - pose proof (offPass_ok (S (S p)) p _ _ _ (jpp W) (G1F st2) (Fb2F st3) (2 * p + 3) HoB HpB Hdeb ltac:(lia) ltac:(lia)) as HO.
    rewrite <- UoN_eq, <- lin3m2_rcfg.KdF_eq, Z_nat_N. exact HO.
  - lia.
Qed.
End Chk.
