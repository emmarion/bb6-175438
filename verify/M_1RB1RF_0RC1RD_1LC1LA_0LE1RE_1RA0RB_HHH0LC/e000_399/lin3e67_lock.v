From L3 Require lin3e16_chk lin3m3_ovf lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3d16_seeds lin3e16_child lin3e19_cert lin3s7_blk lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_m3 lin3e56_memo lin3e63_step lin3e65_const lin3e65_tp lin3e65_lock lin3e67_pre lin3e67_alg lin3e67_step.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition LkCf (p : nat) (c : cst) (K : lev) : Z :=
  3 * (2 * Z.of_N (cwF K) + 2 * cUA c - 2 * WA p + 2 * cCA c - 2 * cKd c + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_N (6 * LpN p + qKv K)
       - Z.of_N (lin3s7_blk.cellsW (blkFast (2 * p + 5) 0)) - cO (4 * p + 11) 0 - (lin3e16_chk.U16c (2 * p + 4) 4 - 4)
       - Z.of_nat (debc (2 * p + 4)) - Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)))
  + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 262.
Lemma LkC_f p c K : LkC p c K = LkCf p c K.
Proof. unfold LkC, LkCf. rewrite lin3e16_chk.U16c_eq. change (Z.of_nat 4) with 4. lia. Qed.
Definition LCI (l : Lv) : bool := LkCf (lp l) (lc l) (KfL (lp l)) =? 54 * Z.of_nat (lp l) + 21 + 6 * cUB (lc l).
Definition LockedL (m0 : nat) (l : Lv) : Prop := S (lp l) = pk (S m0) /\ lgB l = gBk m0 /\ lgA l - cUA (lc l) = zAk m0.
Local Opaque L3.lin3e17_abs.absQ L3.lin3e17_val.dtsN L3.lin3b1_jump.blkFast L3.lin3e16_child.FF L3.lin3e16_child.cO L3.lin3d25_comp.Uout L3.lin3d27_death.Kd L3.lin3e19_cert.debc L3.lin3e29_m3.lifeSZ L3.lin3e65_child.UcR L3.lin3e23_seq.zB L3.lin3e65_tp.YgL L3.lin3e29_m3.eEnd L3.lin3e23_seq.affL L3.lin3e29_m3.aSZ L3.lin3e23_seq.WB L3.lin3e9_unit.KR L3.lin3r13_psi.psi L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF Z.pow Z.of_nat L3.lin3e23_seq.affL.
Theorem lock_from_LCI m0 w l : NumL l -> LockedL m0 l -> oddC (S m0) w l = true -> LCI l = true -> lockB (S m0) l = true.
Proof.
  intros (Hp & HgA & HgB & HC) (Ep & EgB & EgA) HB HL.
  unfold oddC in HB. repeat (apply andb_prop in HB as [HB ?]).
  match goal with Hx : kOK _ _ = true |- _ => rename Hx into HK end.
  match goal with Hx : prefB _ _ _ _ _ _ _ _ _ _ _ (Z.to_N (tAz l)) = true |- _ => rename Hx into PA end.
  match goal with Hx : (15 * (tAz l - 6) =? _) = true |- _ => apply Z.eqb_eq in Hx; rename Hx into LN end.
  match goal with Hx : Nat.leb 2 _ = true |- _ => apply Nat.leb_le in Hx; rename Hx into Hk2 end.
  unfold LCI in HL. apply Z.eqb_eq in HL. rewrite <- LkC_f in HL.
  set (p := lp l) in *. set (c := lc l) in *. set (K := KfL p) in *. set (gA := lgA l) in *. set (gB := lgB l) in *.
  set (kk := Nat.pred (kOf l)) in *.
  assert (Ekk : S kk = kOf l) by (unfold kk; lia).
  assert (Haff : affL p c (S kk) (gA - cUA c) (gB - cUB c) = true) by (rewrite Ekk; apply kStop_affL).
  pose proof (affL_ok p c gA gB Hp (S kk) O Haff kk ltac:(lia)) as HA.
  destruct (affOK_ok p c gA gB kk HA) as ((_ & _ & _ & HG) & _).
  assert (HF : cKd c <= eEnd p c gA gB kk (aSZ p K (GsL p c gA gB kk) - 2)).
  { unfold prefB in PA. cbv zeta in PA. repeat (apply andb_prop in PA as [PA ?]).
    match goal with Hx : endB _ _ _ _ _ (aSZ _ _ _ - 2) = true |- _ => rename Hx into HE end.
    unfold endB in HE. repeat (apply andb_prop in HE as [HE ?]).
    match goal with Hx : (cKd _ <=? _) = true |- _ => apply Z.leb_le in Hx; exact Hx end. }
  pose proof (lock_alg p c K gA gB kk Hp HK ltac:(lia) HF) as EA.
  rewrite <- (N15_f p c K gA gB kk Hp HK) in LN.
  unfold lockB. fold p c K gA gB kk. apply Z.eqb_eq. rewrite <- tpF15_f.
  unfold IZ in EA. unfold eAz. rewrite aL_S.
  assert (Epz : Z.of_nat p = 46 * aL m0 + 12) by (cbn [pk] in Ep; unfold aL; lia).
  unfold gBk, zAk in *. fold gB in EgB.
  set (tA := tAz l) in *. set (T0 := tpF15 p c K gA gB kk 0) in *. set (NN := N15 p c K gA gB kk) in *.
  set (LK := LkC p c K) in *. set (a := aL m0) in *. set (UA := cUA c) in *. set (UB := cUB c) in *.
  clearbody tA T0 NN LK a UA UB. clearbody gA gB. clear - EA LN HL Epz EgA EgB. lia.
Qed.
Local Transparent L3.lin3e17_abs.absQ L3.lin3e17_val.dtsN L3.lin3b1_jump.blkFast L3.lin3e16_child.FF L3.lin3e16_child.cO L3.lin3d25_comp.Uout L3.lin3d27_death.Kd L3.lin3e19_cert.debc L3.lin3e29_m3.lifeSZ L3.lin3e65_child.UcR L3.lin3e23_seq.zB L3.lin3e65_tp.YgL L3.lin3e29_m3.eEnd L3.lin3e23_seq.affL L3.lin3e29_m3.aSZ L3.lin3e23_seq.WB L3.lin3e9_unit.KR L3.lin3r13_psi.psi L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF Z.pow Z.of_nat L3.lin3e23_seq.affL.
Theorem stepL m0 w l : lvSt l -> NumL l -> LockedL m0 l -> oddC (S m0) w l = true -> LCI l = true ->
  lvSt (nextO (S m0) l) /\ NumL (nextO (S m0) l) /\ LockedL (S m0) (nextO (S m0) l).
Proof.
  intros HS HN HLk HB HL.
  pose proof (lock_from_LCI m0 w l HN HLk HB HL) as HLo.
  destruct (stepO (S m0) w l HS HN ltac:(unfold oddB; rewrite HB, HLo; reflexivity)) as [S1 N1].
  split; [exact S1|]. split; [exact N1|].
  unfold oddC in HB. repeat (apply andb_prop in HB as [HB ?]). apply Nat.eqb_eq in HB.
  change (S (4 * lp l + 10) = pk (S (S m0)) /\ gBk (S m0) = gBk (S m0) /\
          lin3s9_uo.UoQ (4 * lp l + 11) + zAk (S m0) - lin3s9_uo.UoQ (S (4 * lp l + 10)) = zAk (S m0)).
  split; [lia|]. split; [reflexivity|].
  replace (S (4 * lp l + 10)) with (4 * lp l + 11)%nat by lia. lia.
Qed.
