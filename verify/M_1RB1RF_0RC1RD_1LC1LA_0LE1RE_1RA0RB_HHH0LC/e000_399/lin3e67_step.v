From L3 Require lin3e16_chk lin3s13_konst lin3s2_train lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3d16_seeds lin3d25_comp lin3d26_debris lin3e16_child lin3e19_cert lin3e17_abs lin3e17_val lin3e22_chk lin3e23_body lin3e23_seq lin3e29_chain lin3e29_m3 lin3e31_cert lin3e56_memo lin3e57_fun lin3e63_step lin3e65_tail lin3e65_use lin3e65_const lin3e65_child lin3e65_tp lin3e65_lock lin3e67_pre lin3e67_next.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition N15f p c K gA0 gB0 k : Z :=
  UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4
  + 5 * (3 * (Z.of_N (cwF K) + Z.of_N (GsL p c gA0 gB0 k) + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + 12 * Z.of_nat p + 51)
         + 3 * (Z.of_N (Fb2L p c K gA0 gB0 k) - 4) + 2 * FF (2 * p + 4) + 24 * Z.of_nat p + 103).
Lemma N15_f p c K gA0 gB0 k : (1 <= p)%nat -> kOK p K = true -> N15 p c K gA0 gB0 k = N15f p c K gA0 gB0 k.
Proof. intros Hp HK. destruct (kOK_more p K Hp HK) as [E _]. unfold N15, N15f, nEcE. rewrite E. reflexivity. Qed.
Record Wit := mkW { wk0 : nat; wjw1 : nat; wjw : nat; wj0 : nat; wj1 : nat; wj2 : nat; wkr : nat; wk0c : nat; wj : nat;
                    wh1 : N; wr1 : N; wk2 : nat }.
Section StepO.
Variables (m : nat) (w : Wit) (l : Lv).
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation K := (KfL (lp l)).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation Qn := (4 * lp l + 11)%nat.
Definition eAz : Z := -53 - 178 * aL m.
Definition eBz : Z := 10 - 58 * aL m.
Definition tAz : Z := N15f p c K gA gB kk / 15 + 6.
Definition tpz : Z := tAz + eBz - eAz.
Definition roomZ (t : Z) : bool :=
  (Z.of_nat (debc (2 * p + 4)) + lin3e16_chk.U16c (2 * p + 4) 4 <=? gSZ p K (GsL p c gA gB kk) (FbE p c gA gB kk (t - 2))) &&
  (Z.of_nat (debc (2 * p + 4)) <=? gSZ p K (GsL p c gA gB kk) (FbE p c gA gB kk (t - 2))).
Definition oddC : bool :=
  Nat.eqb Qn (pk (S m)) && Nat.leb 2 (kOf l) && kOK p K &&
  prefB p c K gA gB (lNA l) 0 kk (wk0 w) (wjw1 w) (wjw w) (Z.to_N tpz) &&
  prefB p c K gA gB (lNA l) 0 kk (wk0 w) (wjw1 w) (wjw w) (Z.to_N tAz) &&
  lin3e29_chain.stopB p (wj0 w) (wj1 w) (wj2 w) K (GsL p c gA gB kk) (Fb2L p c K gA gB kk) && debB (2 * p + 4) &&
  (0 <=? YgL p c K gA gB kk) && (7 <=? Fb2L p c K gA gB kk)%N &&
  certF2B (2 * p + 4) (Z.to_N (YgL p c K gA gB kk)) (wkr w) (wk0c w) (wj w) (wh1 w) (wr1 w) (wk2 w) &&
  roomZ tpz && roomZ tAz &&
  (15 * (tAz - 6) =? N15f p c K gA gB kk) &&
  (0 <=? lin3s9_uo.UoQ Qn + zAk m) &&
  (lin3s9_uo.UoQ (Qn - 1) - lin3s13_konst.KturnF13 (Qn - 1) =? -4) && (gBk m <=? lin3s2_train.pw2 Qn).
Definition lockB : bool := 15 * tAz - tpF15f p c K gA gB kk 0 =? 15 * eAz.
Definition oddB : bool := oddC && lockB.
Definition nTkAo : list N := [2%N; Z.to_N tpz] ++ deb p c gA gB (kOf l) ++ lTkA l.
Definition nTkBo : list N := [2%N; Z.to_N (tokB1Z m); 2%N; Z.to_N tAz] ++ deb p c gA gB (kOf l) ++ lTkA l.
Definition nextO : Lv :=
  mkLv (4 * p + 10) (cstF (4 * p + 10)) (lin3s9_uo.UoQ Qn + zAk m) (gBk m) (WB (4 * p + 10) - 2) nTkAo nTkBo
       (Z.to_N (lin3s2_train.pw2 Qn + 1200 * aL m + 676)) (Z.to_N (WB (4 * p + 10) - 2)) 0 0.
End StepO.
Definition NumL (l : Lv) : Prop := (1 <= lp l)%nat /\ 0 <= lgA l /\ 0 <= lgB l /\ cstOK (lp l) (lc l) = true.
Theorem stepO m w l : lvSt l -> NumL l -> oddB m w l = true -> lvSt (nextO m l) /\ NumL (nextO m l).
Proof.
  intros (HKA & HKB & MA & MB & _) (Hp & HgA & HgB & HC) HB.
  unfold oddB, oddC, lockB in HB. repeat (apply andb_prop in HB as [HB ?]).
  repeat match goal with
  | Hx : (_ <=? _)%Z = true |- _ => apply Z.leb_le in Hx
  | Hx : (_ =? _)%Z = true |- _ => apply Z.eqb_eq in Hx
  | Hx : (_ <=? _)%N = true |- _ => apply N.leb_le in Hx
  | Hx : Nat.leb _ _ = true |- _ => apply Nat.leb_le in Hx
  end.
  apply Nat.eqb_eq in HB. rename HB into EQ.
  match goal with Hx : kOK _ _ = true |- _ => rename Hx into HK end.
  match goal with Hx : prefB _ _ _ _ _ _ _ _ _ _ _ (Z.to_N (tpz m l)) = true |- _ => rename Hx into PB end.
  match goal with Hx : prefB _ _ _ _ _ _ _ _ _ _ _ (Z.to_N (tAz l)) = true |- _ => rename Hx into PA end.
  match goal with Hx : lin3e29_chain.stopB _ _ _ _ _ _ _ = true |- _ => rename Hx into HS end.
  match goal with Hx : debB _ = true |- _ => rename Hx into Hdeb end.
  match goal with Hx : certF2B _ _ _ _ _ _ _ _ = true |- _ => rename Hx into HCt end.
  match goal with Hx : roomZ l (tpz m l) = true |- _ => rename Hx into RB end.
  match goal with Hx : roomZ l (tAz l) = true |- _ => rename Hx into RA end.
  match goal with Hx : 15 * (tAz l - 6) = _ |- _ => rename Hx into LN end.
  match goal with Hx : _ = 15 * eAz m |- _ => rename Hx into LA end.
  match goal with Hx : _ = -4 |- _ => rename Hx into HU4 end.
  match goal with Hx : gBk m <= _ |- _ => rename Hx into HzB2 end.
  match goal with Hx : 0 <= lin3s9_uo.UoQ _ + zAk m |- _ => rename Hx into HzA end.
  set (p := lp l) in *. set (c := lc l) in *. set (K := KfL p) in *. set (gA := lgA l) in *. set (gB := lgB l) in *.
  set (kk := Nat.pred (kOf l)) in *.
  assert (Ekk : S kk = kOf l) by (unfold kk; lia).
  assert (Haff : affL p c (S kk) (gA - cUA c) (gB - cUB c) = true) by (rewrite Ekk; apply kStop_affL).
  assert (T3 : (3 <= Z.to_N (tpz m l))%N /\ (3 <= Z.to_N (tAz l))%N).
  { split.
    - pose proof PB as PB'. unfold prefB in PB'. cbv zeta in PB'. repeat (apply andb_prop in PB' as [PB' ?]). apply N.leb_le. assumption.
    - pose proof PA as PA'. unfold prefB in PA'. cbv zeta in PA'. repeat (apply andb_prop in PA' as [PA' ?]). apply N.leb_le. assumption. }
  destruct T3 as [T3p T3a].
  assert (Etp : Z.of_N (Z.to_N (tpz m l)) = tpz m l) by lia.
  assert (EtA : Z.of_N (Z.to_N (tAz l)) = tAz l) by lia.
  destruct (level_closed m) as (_ & _ & _ & HAe & HBe & _). cbv zeta in HAe, HBe.
  rewrite EQ in *.
  rewrite Uo_eq in HzA. rewrite Uo_eq, Kt_eq in HU4.
  pose proof (gapB_val m ltac:(apply Z.eqb_eq; rewrite Uo_eq, Kt_eq; exact HU4)) as EgB. fold (aL m) in EgB. fold (gBk m) in EgB.
  rewrite lin3s2_train.pw2_eq in HzB2.
  rewrite <- (N15_f p c K gA gB kk Hp HK) in LN. rewrite <- tpF15_f in LA.
  assert (LB : 15 * Z.of_N (Z.to_N (tpz m l)) - tpF15 p c K gA gB kk 0 = 15 * eBk (S m)).
  { rewrite Etp, HBe. unfold tpz, eAz, eBz, aL in *. lia. }
  assert (LA' : 15 * Z.of_N (Z.to_N (tAz l)) - tpF15 p c K gA gB kk 0 = 15 * eAk (S m)).
  { rewrite EtA, HAe. unfold eAz, aL in LA. exact LA. }
  assert (LN' : 15 * (Z.of_N (Z.to_N (tAz l)) - 6) = N15 p c K gA gB kk) by (rewrite EtA; exact LN).
  unfold roomZ in RB, RA. fold p c K gA gB kk in RB, RA.
  apply andb_prop in RB as [RB1 RB2]. apply andb_prop in RA as [RA1 RA2].
  apply Z.leb_le in RB1, RB2, RA1, RA2.
  rewrite lin3e16_chk.U16c_eq in RB1, RA1. change (Z.of_nat 4) with 4 in RB1, RA1.
  rewrite <- Etp in RB1, RB2. rewrite <- EtA in RA1, RA2.
  assert (HzB : 0 <= gapB m) by (rewrite EgB; unfold gBk, aL; lia).
  assert (HzB2' : gapB m <= 2 ^ muZ (pk (S m))) by (rewrite EgB; exact HzB2).
  pose proof (MB O) as MB0'.
  destruct (memo_next p c K gA gB (lNA l) 0 kk (map N.to_nat (lTkA l)) (map N.to_nat (lTkB l)) m Hp HgA HgB HC HK Haff ltac:(lia)
              HKA HKB MA MB0' EQ (wk0 w) (wjw1 w) (wjw w) (wj0 w) (wj1 w) (wj2 w) (wkr w) (wk0c w) (wj w) (wh1 w) (wr1 w) (wk2 w)
              (Z.to_N (tpz m l)) (Z.to_N (tAz l)) PB PA HS Hdeb ltac:(assumption) ltac:(assumption) HCt ltac:(lia) RB2 RA2 ltac:(lia) LB LA' LN' HzA HzB HzB2')
    as (GA2 & GB2 & NA1 & NB1 & NB01 & EH).
  assert (ED : map N.to_nat (deb p c gA gB (kOf l)) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 (S kk)))).
  { rewrite Ekk. apply (deb_dstk p c gA gB Hp HgA HgB HC). apply kStop_affL. }
  assert (EKA : map N.to_nat (nTkAo m l) = KAn p gA gB kk (map N.to_nat (lTkA l)) (Z.to_N (tpz m l))).
  { unfold nTkAo, KAn, K1n. fold p c gA gB. rewrite !map_app, ED. reflexivity. }
  assert (EKB : map N.to_nat (nTkBo m l) = KBn p gA gB kk (map N.to_nat (lTkA l)) m (Z.to_N (tAz l))).
  { unfold nTkBo, KBn, K1n. fold p c gA gB. rewrite !map_app, ED. cbn [map app].
    pose proof (tokB1_val m) as ET. replace (N.to_nat (Z.to_N (tokB1Z m))) with (tokB1 m) by lia. reflexivity. }
  assert (EP : (4 * p + 10 = pk (S m) - 1)%nat) by lia.
  split.
  - unfold lvSt, nextO, MemoSt. cbn [lp lc lgA lgB lNA lTkA lTkB lgSB]. fold p c gA gB.
    rewrite EKA, EKB, EP, EQ, Uo_eq.
    replace (Z.to_nat (gBk m)) with (gBn' m) by (unfold gBn'; rewrite EgB; reflexivity).
    change (Z.to_nat (Uout (pk (S m)) + zAk m)) with (gAn' m).
    split; [exact GA2|]. split; [exact GB2|]. split; [apply NA1|]. split; [intro NBx; apply NB1|].
    intros NB0 HN0. apply NB01.
    rewrite lin3s2_train.pw2_eq in HN0. unfold aL in HN0. lia.
  - unfold NumL, nextO. cbn [lp lc lgA lgB]. fold p.
    split; [lia|]. split; [rewrite EQ, Uo_eq; exact HzA|]. split; [unfold gBk, aL; lia | apply cstF_ok].
Qed.
