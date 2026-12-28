(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import c3_to_d16_seeds c4_to_e30_gen c4_to_r14_win d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e0_to_e0_fastphi
 e12_to_e12_place e15_to_e17_bval e1b_to_e1b_sim8 e22_aend_to_aend e22_to_e57_ev e25_to_e67_next e31_cert_to_cert e35_to_e702_origin e9_to_e16_pi m3_to_s6_dd.
From L3 Require lin3e36_deb lin3e55_chk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e63_step.
Import lin3r_rules lin3d26_debris lin3d25_comp lin3e23_body lin3e23_seq lin3e0_fastphi lin3e56_memo.
Definition cstF (p : nat) : cst :=
  Build_cst (lin3s9_uo.UoQ (S p)) (lin3s9_uo.UoQ p) (lin3s13_konst.cAN13 (S p)) (lin3s13_konst.cAN13 p)
            (lin3s13_konst.TN13 (S p)) (lin3s13_konst.TN13 p) (lin3s13_konst.KdF13 p).
Lemma cstF_ok p : cstOK p (cstF p) = true.
Proof. unfold cstOK, cstF. cbn [cUA cUB cCA cCB cTA cTB cKd]. rewrite !Z.eqb_refl. reflexivity. Qed.
Section K.
Variables (p : nat) (c : cst).
Local Open Scope Z_scope.
Fixpoint kStop (fuel : nat) (a b : Z) (k : nat) : nat :=
  match fuel with
  | O => k
  | S f => let a' := stA p c a b in let b' := stB p c b a' in
           if mok (cUA c) (cTA c) a a' && mok (cUB c) (cTB c) b b' &&
              (1 <=? WB p - cCB c - 3 * b) && (1 <=? WA p - cCA c - 3 * a') && (1 <=? WA p - cCA c - 3 * a)
           then kStop f a' b' (S k) else k
  end.
Lemma kStop_spec fuel : forall a b k, exists n, kStop fuel a b k = (k + n)%nat /\ affL p c n a b = true.
Proof.
  induction fuel as [|f IH]; intros a b k.
  - exists O. split; [cbn [kStop]; lia|reflexivity].
  - cbn [kStop]. cbv zeta.
    destruct (mok (cUA c) (cTA c) a (stA p c a b) && mok (cUB c) (cTB c) b (stB p c b (stA p c a b)) &&
              (1 <=? WB p - cCB c - 3 * b) && (1 <=? WA p - cCA c - 3 * stA p c a b) && (1 <=? WA p - cCA c - 3 * a))%bool eqn:E.
    + destruct (IH (stA p c a b) (stB p c b (stA p c a b)) (S k)) as [n [E1 E2]].
      exists (S n). split; [lia|]. cbn [affL]. cbv zeta. rewrite E, E2. reflexivity.
    + exists O. split; [lia|reflexivity].
Qed.
End K.
Definition kStopF (p : nat) (c : cst) (gA gB : Z) : nat := kStop p c p (gA - cUA c)%Z (gB - cUB c)%Z 0.
Lemma kStop_affL p c gA gB : affL p c (kStopF p c gA gB) (gA - cUA c)%Z (gB - cUB c)%Z = true.
Proof.
  unfold kStopF. destruct (kStop_spec p c p (gA - cUA c)%Z (gB - cUB c)%Z 0) as [n [E1 E2]].
  rewrite E1. exact E2.
Qed.
Section Deb.
Variables (p : nat) (c : cst) (gA gB : Z).
Local Open Scope Z_scope.
Definition tkZ (a : Z) : N := Z.to_N (WA p - cCA c - 3 * a + 2).
Definition tokA (i : nat) : N := tkZ (zA p c gA gB i).
Fixpoint debR (k : nat) : list N := match k with O => [] | S k' => 2%N :: tokA k' :: debR k' end.
Fixpoint debGo (n : nat) (a b : Z) (acc : list N) : list N :=
  match n with
  | O => acc
  | S n' => let a' := stA p c a b in debGo n' a' (stB p c b a') (2%N :: tkZ a :: acc)
  end.
Definition deb (k : nat) : list N := debGo k (gA - cUA c) (gB - cUB c) [].
Lemma debGo_spec n : forall i, debGo n (zA p c gA gB i) (zB p c gA gB i) (debR i) = debR (i + n).
Proof.
  induction n as [|n IH]; intro i.
  - cbn [debGo]. rewrite Nat.add_0_r. reflexivity.
  - cbn [debGo]. cbv zeta. rewrite <- zA_S, <- zB_S.
    change (2%N :: tkZ (zA p c gA gB i) :: debR i) with (debR (S i)).
    rewrite (IH (S i)). f_equal. lia.
Qed.
Lemma deb_eq k : deb k = debR k.
Proof. exact (debGo_spec k O). Qed.
Lemma deb_S k : deb (S k) = 2%N :: tokA k :: deb k.
Proof. rewrite !deb_eq. reflexivity. Qed.
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA.
Hypothesis HgB : 0 <= gB.
Hypothesis HC : cstOK p c = true.
Lemma dstk_snoc A m : dstk (A ++ [m]) = [2; 3 + m]%nat ++ dstk A.
Proof. induction A as [|a A IH]; cbn [app dstk]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Theorem deb_dstk k : affL p c k (gA - cUA c) (gB - cUB c) = true ->
  map N.to_nat (deb k) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 k)).
Proof.
  intro HL.
  assert (HAff : forall i, (i < k)%nat -> affOK p c gA gB i = true).
  { intros i Hi. apply (affL_ok p c gA gB Hp k O HL). lia. }
  pose proof (z_eq p c gA gB Hp HgA HgB HC k HAff) as HZ.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  assert (G : forall j, (j <= k)%nat -> map N.to_nat (deb j) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 j))).
  { induction j as [|j IH]; intro Hj; [reflexivity|].
    rewrite seq_S, map_app. cbn [map Nat.add]. rewrite dstk_snoc, deb_S. cbn [map app]. rewrite (IH ltac:(lia)).
    f_equal. f_equal.
    destruct (HZ j ltac:(lia)) as [E1 _].
    destruct (affOK_ok p c gA gB j (HAff j ltac:(lia))) as (_ & _ & _ & _ & A5).
    pose proof (mmem_S (S p) (eA p (Z.to_nat gA) (Z.to_nat gB) j)) as HM. rewrite E1, ECA in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * S p + 3)) with (WA p) in HM. specialize (HM A5).
    rewrite <- E1 in HM at 1. unfold tokA, tkZ. fold (mA p (Z.to_nat gA) (Z.to_nat gB) j) in HM. lia. }
  exact (G k (le_n k)).
Qed.
End Deb.
Definition kOf (l : Lv) : nat := kStopF (lp l) (lc l) (lgA l) (lgB l).
End lin3e63_step.

Module lin3e65_lock.
Import lin3b1_jump lin3e19_cert lin3e22_chk lin3e23_seq lin3e29_m3 lin3e16_child lin3e65_child lin3e65_tp lin3s7_blk lin3e15_psi.
Local Open Scope Z_scope.
Definition KfL (p : nat) : lev :=
  let wf := blkFast (S p) (lin3e0_fastphi.LpF (S p) - 3) in
  Build_lev (Ev wf) (cellsW wf) (Z.to_N ((2 * 4 ^ Z.of_nat (S p) - 32 - 6 * Z.of_nat (p - 1)) / 3))
            (cellsW (blkFast (2 * p + 4) 0)) (N.of_nat (lin3m3_ovf.cOvN (2 * p + 4))).
Definition tpF15f p c K gA0 gB0 k (e : Z) : Z :=
  15 * (e + cO (4 * p + 11) 0 + lin3e16_chk.U16c (2 * p + 4) 4 + Z.of_nat (debc (2 * p + 4)) + lifeSZ p K (GsL p c gA0 gB0 k)
        + Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)) + 4 + cKd c - cCB c + WB p - 4 * zB p c gA0 gB0 k + 2)
  + UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4.
Lemma tpF15_f p c K gA0 gB0 k e : tpF15 p c K gA0 gB0 k e = tpF15f p c K gA0 gB0 k e.
Proof. unfold tpF15, tpF15f. rewrite lin3e16_chk.U16c_eq. change (Z.of_nat 4) with 4. lia. Qed.
End lin3e65_lock.

Module lin3e67_step.
Import lin3b1_jump lin3d16_seeds lin3d25_comp lin3d26_debris lin3e16_child lin3e19_cert lin3e17_abs lin3e17_val lin3e22_chk lin3e23_body lin3e23_seq
 lin3e29_chain lin3e29_m3 lin3e31_cert lin3e56_memo lin3e57_fun lin3e63_step lin3e65_tail lin3e65_use lin3e65_const lin3e65_child lin3e65_tp
 lin3e65_lock lin3e67_pre lin3e67_next.
Local Open Scope Z_scope.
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
       (Z.to_N (lin3s2_train.pw2 Qn + 1200 * aL m + 676)) (Z.to_N (WB (4 * p + 10) - 2)).
End StepO.
Definition NumL (l : Lv) : Prop := (1 <= lp l)%nat /\ 0 <= lgA l /\ 0 <= lgB l /\ cstOK (lp l) (lc l) = true.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3b1_jump.LpN.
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
  destruct (memo_next p c K gA gB (lNA l) 0 kk (map N.to_nat (lTkA l)) (map N.to_nat (lTkB l)) m Hp HgA HgB HC HK Haff ltac:(clear - H14 T3a T3p kk;lia)
              HKA HKB MA MB0' EQ (wk0 w) (wjw1 w) (wjw w) (wj0 w) (wj1 w) (wj2 w) (wkr w) (wk0c w) (wj w) (wh1 w) (wr1 w) (wk2 w)
              (Z.to_N (tpz m l)) (Z.to_N (tAz l)) PB PA HS Hdeb ltac:(assumption) ltac:(assumption) HCt ltac:(clear - K RB1 c gA gB kk p;lia) RB2 RA2 ltac:(clear - K RA1 c gA gB kk p;lia) LB LA' LN' HzA HzB HzB2')
    as (GA2 & GB2 & NA1 & NB1 & NB01 & EH).
  assert (ED : map N.to_nat (deb p c gA gB (kOf l)) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 (S kk)))).
  { rewrite Ekk. apply (deb_dstk p c gA gB Hp HgA HgB HC). apply kStop_affL. }
  assert (EKA : map N.to_nat (nTkAo m l) = KAn p gA gB kk (map N.to_nat (lTkA l)) (Z.to_N (tpz m l))).
  { unfold nTkAo, KAn, K1n. fold p c gA gB. rewrite !map_app, ED. reflexivity. }
  assert (EKB : map N.to_nat (nTkBo m l) = KBn p gA gB kk (map N.to_nat (lTkA l)) m (Z.to_N (tAz l))).
  { unfold nTkBo, KBn, K1n. fold p c gA gB. rewrite !map_app, ED. cbn [map app].
    pose proof (tokB1_val m) as ET. replace (N.to_nat (Z.to_N (tokB1Z m))) with (tokB1 m) by lia. reflexivity. }
  assert (EP : (4 * p + 10 = pk (S m) - 1)%nat) by (clear - EQ H14 HAe HBe Hp K LA' LB T3a T3p c gA gB kk p;lia).
  split.
  - unfold lvSt, nextO, MemoSt. cbn [lp lc lgA lgB lNA lTkA lTkB lgSB]. fold p c gA gB.
    rewrite EKA, EKB, EP, EQ, Uo_eq.
    replace (Z.to_nat (gBk m)) with (gBn' m) by (unfold gBn'; rewrite EgB; reflexivity).
    change (Z.to_nat (Uout (pk (S m)) + zAk m)) with (gAn' m).
    split; [exact GA2|]. split; [exact GB2|]. split; [apply NA1|]. split; [intro NBx; apply NB1|].
    intros NB0 HN0. apply NB01.
    rewrite lin3s2_train.pw2_eq in HN0. unfold aL in HN0. clear - EH EQ H14 HN0 Hp T3a T3p p;lia.
  - unfold NumL, nextO. cbn [lp lc lgA lgB]. fold p.
    split; [(clear - EQ H14 Hp T3a T3p p;lia)|]. split; [rewrite EQ, Uo_eq; exact HzA|]. split; [unfold gBk, aL; lia | apply cstF_ok].
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3b1_jump.LpN.
End lin3e67_step.

Module lin3e67_lock.
Import lin3b1_jump lin3d16_seeds lin3e16_child lin3e19_cert lin3s7_blk lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_m3 lin3e56_memo
 lin3e63_step lin3e65_const lin3e65_tp lin3e65_lock lin3e67_pre lin3e67_alg lin3e67_step.
Local Open Scope Z_scope.
Definition LkCf (p : nat) (c : cst) (K : lev) : Z :=
  3 * (2 * Z.of_N (cwF K) + 2 * cUA c - 2 * WA p + 2 * cCA c - 2 * cKd c + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_N (6 * LpN p + qKv K)
       - Z.of_N (lin3s7_blk.cellsW (blkFast (2 * p + 5) 0)) - cO (4 * p + 11) 0 - (lin3e16_chk.U16c (2 * p + 4) 4 - 4)
       - Z.of_nat (debc (2 * p + 4)) - Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)))
  + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 262.
Lemma LkC_f p c K : LkC p c K = LkCf p c K.
Proof. unfold LkC, LkCf. rewrite lin3e16_chk.U16c_eq. change (Z.of_nat 4) with 4. lia. Qed.
Definition LCI (l : Lv) : bool := LkCf (lp l) (lc l) (KfL (lp l)) =? 54 * Z.of_nat (lp l) + 21 + 6 * cUB (lc l).
Definition LockedL (m0 : nat) (l : Lv) : Prop := S (lp l) = pk (S m0) /\ lgB l = gBk m0 /\ lgA l - cUA (lc l) = zAk m0.
Local Opaque lin3e17_abs.absQ lin3e17_val.dtsN lin3b1_jump.blkFast lin3e16_child.FF lin3e16_child.cO lin3e19_cert.debc lin3e29_m3.eEnd lin3e29_m3.aSZ Z.of_nat
 lin3e23_seq.affL Z.to_N Z.of_N lin3b1_jump.LpN.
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
Local Transparent Z.to_N Z.of_N lin3b1_jump.LpN lin3e17_abs.absQ lin3e17_val.dtsN lin3b1_jump.blkFast lin3e16_child.FF lin3e16_child.cO lin3e19_cert.debc
 lin3e29_m3.eEnd lin3e29_m3.aSZ Z.of_nat lin3e23_seq.affL.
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
End lin3e67_lock.

Module lin3m1_mod4.
Import lin3k_phi lin3b1_jump lin3d14_kappa.
Local Open Scope Z_scope.
Lemma dsum_phiO_0 q : dsum (phiO q 0) = (4 + SW q)%nat.
Proof. unfold phiO, SW. cbn [Nat.eqb dsum]. rewrite dsum_app. cbn [dsum]. lia. Qed.
End lin3m1_mod4.

Module lin3e69_lci.
Import lin3b1_jump lin3d14_kappa lin3d16_seeds lin3e16_child lin3e19_cert lin3s7_blk lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e56_memo
 lin3e63_step lin3e65_child lin3e65_lock lin3e67_step lin3e67_lock lin3e35_kap lin3e35_cst lin3e36_deb.
Local Open Scope Z_scope.
Definition k1 (n : nat) : Z := Z.of_N (kapG 1 n).
Definition k3 (n : nat) : Z := Z.of_N (kapG 3 n).
Definition LN_ (n : nat) : Z := Z.of_N (LpN n).
Lemma SW13_k1 n : Z.of_nat (lin3s13_konst.SW13 n) = k1 n.
Proof. rewrite lin3s13_konst.SW13_eq, <- lin3s6_kd.SWQ_eq. unfold k1. rewrite <- SWQ_gen. lia. Qed.
Lemma SW_k1 n : Z.of_nat (lin3d14_kappa.SW n) = k1 n.
Proof. rewrite <- lin3m2_rcfg.SWF_eq, <- lin3s13_konst.SW13_eq. apply SW13_k1. Qed.
Lemma UoQ_k n : (1 <= n)%nat -> lin3s9_uo.UoQ n = 6 * LN_ n - 4 + k1 n - k3 n.
Proof. intro H. rewrite lin3s9_uo.UoQ_eq, (UoN_gen n H). reflexivity. Qed.
Lemma KdF13_k n : (1 <= n)%nat -> lin3s13_konst.KdF13 n = 2 * LN_ n - 2 * Z.of_nat n + 2 - k1 n.
Proof. intro H. rewrite lin3s13_konst.KdF13_eq, <- lin3s6_kd.KdC_eq, (KdC_gen n H). reflexivity. Qed.
Lemma cAN13_k P : lin3s13_konst.cAN13 P = 6 * Z.of_nat P + 8 + 3 * k1 P.
Proof. unfold lin3s13_konst.cAN13, lin3s13_konst.c1N13. rewrite !SW13_k1. lia. Qed.
Lemma TN13_k P : lin3s13_konst.TN13 P = 2 * Z.of_nat P + 2 + k1 P.
Proof. unfold lin3s13_konst.TN13. rewrite SW13_k1. lia. Qed.
Lemma cwF_k p : Z.of_N (cwF (KfL p)) = k3 (S p).
Proof. unfold KfL. cbn [cwF]. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma qKv_qK p : (1 <= p)%nat -> qKv (KfL p) = lin3e17_law.qK (p - 1).
Proof.
  intro Hp. unfold KfL. cbn [qKv]. pose proof (lin3e17_law.qK_closed (p - 1)) as E.
  replace (S (S (p - 1))) with (S p) in E by lia.
  replace (2 * 4 ^ Z.of_nat (S p) - 32 - 6 * Z.of_nat (p - 1)) with (Z.of_N (lin3e17_law.qK (p - 1)) * 3) by lia.
  rewrite Z.div_mul by lia. lia.
Qed.
Lemma qKv_k p : (1 <= p)%nat -> 3 * Z.of_N (qKv (KfL p)) = 6 * LN_ p - 24 - 6 * Z.of_nat p.
Proof.
  intro Hp. rewrite (qKv_qK p Hp). pose proof (lin3e17_law.qK_closed (p - 1)) as E.
  replace (S (S (p - 1))) with (S p) in E by lia. pose proof (lin3e17_law.LpN_Z p) as EL. unfold LN_. lia.
Qed.
Lemma absQ_k p : (1 <= p)%nat -> Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) = 6 * LN_ p + Z.of_N (qKv (KfL p)).
Proof.
  intro Hp. rewrite (lin3e22_aend.absQ_G p _ Hp), (qKv_qK p Hp). pose proof (lin3e9_unit.LpN_ge5 p Hp). unfold LN_. lia.
Qed.
Lemma cells0_k n : Z.of_N (lin3s7_blk.cellsW (blkFast (S n) 0)) = 2 + k1 n.
Proof. rewrite blkFast_eq. cbn [blkN N.eqb]. cbv zeta. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl]. unfold k1, kapG. lia. Qed.
Lemma cO0_k P : cO P 0 = 6 * Z.of_nat P + 13 + k1 P.
Proof.
  change 0%N with (N.of_nat 0). rewrite lin3e65_child.cO_dsum, lin3m1_mod4.dsum_phiO_0.
  rewrite Nat2Z.inj_add, SW_k1. lia.
Qed.
Lemma U16c_k n : (1 <= n)%nat -> lin3e16_chk.U16c n 4 = 8 * LN_ n - 2 * Z.of_nat n + 2 - k3 n.
Proof. intro H. rewrite <- lin3e30_gen.U16_fast, (U16_gen n H). reflexivity. Qed.
Lemma cOv_k n : Z.of_nat (lin3m3_ovf.cOvN (S n)) = 2 + k1 (S n) - k1 n.
Proof. rewrite lin3m3_ovf.cOvN_eq. pose proof (cOv_gen n). unfold k1. lia. Qed.
Lemma WA_k p : WA p = 6 * LN_ (S p) + 2.
Proof. unfold WA. apply pow_L. Qed.
Lemma WB_k p : WB p = 6 * LN_ p + 2.
Proof. unfold WB. apply pow_L. Qed.
Lemma FF_k n : FF n = 12 * LN_ n + 4.
Proof. unfold FF. pose proof (lin3e17_law.LpN_Z (S n)) as E. rewrite LpN_S in E. replace (n + 2)%nat with (S (S n)) by lia. unfold LN_. lia. Qed.
Lemma LN_S n : LN_ (S n) = 4 * LN_ n + 1.
Proof. unfold LN_. rewrite LpN_S. lia. Qed.
Theorem LkCf_gen p : (1 <= p)%nat ->
  LkCf p (cstF p) (KfL p) - (54 * Z.of_nat p + 21 + 6 * lin3s9_uo.UoQ p)
  = 3 * (8 * k1 (S p) + 2 * k3 p + k3 (2 * p + 4)
         - (6 * Z.of_nat p - 14 + k1 (4 * p + 11) + k1 (2 * p + 5) + Z.of_nat (debc (2 * p + 4)))).
Proof.
  intro Hp. unfold LkCf, cstF. cbn [cUA cCA cKd].
  rewrite cwF_k, (absQ_k p Hp), WA_k, cAN13_k, (KdF13_k p Hp), (UoQ_k (S p) ltac:(lia)), (UoQ_k p Hp).
  replace (2 * p + 5)%nat with (S (2 * p + 4)) by lia.
  rewrite cells0_k, cOv_k, cO0_k, (U16c_k (2 * p + 4) ltac:(lia)), FF_k.
  rewrite N2Z.inj_add, N2Z.inj_mul. fold (LN_ p). change (Z.of_N 6) with 6.
  pose proof (qKv_k p Hp) as EQ. rewrite LN_S.
  replace (S (2 * p + 4)) with (2 * p + 5)%nat by lia.
  set (q := Z.of_N (qKv (KfL p))) in *. set (L := LN_ p) in *. set (L2 := LN_ (2 * p + 4)).
  set (a := k1 (S p)). set (b := k3 (S p)). set (cc := k1 p). set (d := k3 p). set (e1 := k1 (2 * p + 4)). set (e3 := k3 (2 * p + 4)).
  set (f := k1 (2 * p + 5)). set (g := k1 (4 * p + 11)). set (db := Z.of_nat (debc (2 * p + 4))).
  replace (Z.of_nat (S p)) with (Z.of_nat p + 1) by lia.
  replace (Z.of_nat (4 * p + 11)) with (4 * Z.of_nat p + 11) by lia.
  replace (Z.of_nat (2 * p + 4)) with (2 * Z.of_nat p + 4) by lia.
  clearbody q L L2 a b cc d e1 e3 f g db. lia.
Qed.
Definition lciD (p : nat) : Z :=
  8 * k1 (S p) + 2 * k3 p + k3 (2 * p + 4) - (6 * Z.of_nat p - 14 + k1 (4 * p + 11) + k1 (2 * p + 5) + Z.of_nat (debc (2 * p + 4))).
Lemma LkCf_c p c K : cstOK p c = true -> LkCf p c K = LkCf p (cstF p) K /\ cUB c = lin3s9_uo.UoQ p.
Proof.
  intro H. unfold cstOK in H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with Hx : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in Hx end.
  split; [|symmetry; assumption]. unfold LkCf, cstF. cbn [cUA cCA cKd].
  repeat match goal with Hx : _ = _ |- _ => rewrite Hx; clear Hx end. reflexivity.
Qed.
Theorem LCI_iff l : (1 <= lp l)%nat -> cstOK (lp l) (lc l) = true -> (LCI l = true <-> lciD (lp l) = 0).
Proof.
  intros Hp HC. destruct (LkCf_c (lp l) (lc l) (KfL (lp l)) HC) as [E1 E2].
  pose proof (LkCf_gen (lp l) Hp) as E. fold (lciD (lp l)) in E.
  unfold LCI. rewrite E1, E2, Z.eqb_eq. lia.
Qed.
Local Open Scope N_scope.
Lemma tailm1 k : lin3s7_blk.cellsW (blkN (S k) (N.of_nat k)) = N.of_nat k + 2.
Proof.
  induction k as [|k IH]; [reflexivity|]. pose proof (LpN_lin (S k)).
  rewrite blkN_D by lia. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl].
  replace (N.of_nat (S k) - 1) with (N.of_nat k) by lia. rewrite IH. lia.
Qed.
Lemma kapE_m1 k n : (2 <= k)%nat -> N.of_nat n + 2 = 92 * LpN k + 30 -> kapG 3 n = N.of_nat n + 2.
Proof.
  intros Hk E. pose proof (LpN_lin k) as Hl.
  replace n with ((n - (k + 4)) + S (S (S (S k))))%nat by lia.
  rewrite kapG_split by (try rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S (S k)))) by (rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_C (S k)) by (rewrite !LpN_S; lia).
  cbn [lin3s7_blk.cellsW lin3s7_blk.ccl]. rewrite !LpN_S.
  match goal with |- context [blkN (S k) ?r] => replace r with (N.of_nat k) by lia end.
  rewrite tailm1. lia.
Qed.
Definition statB (p : nat) : bool :=
  (kapG 1 (S p) =? N.of_nat p) && (kapG 3 p =? N.of_nat p) && (kapG 3 (2 * p + 4) =? N.of_nat (2 * p + 6)) &&
  (kapG 1 (4 * p + 11) =? N.of_nat (4 * p + 10)) && (kapG 1 (2 * p + 5) =? N.of_nat (2 * p + 6)) && Nat.eqb (debc (2 * p + 4)) 4.
Lemma stat58 : statB 58 = true. Proof. vm_compute. reflexivity. Qed.
Lemma stat242 : statB 242 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem stats m p : S p = pk (S m) ->
  kapG 1 (S p) = N.of_nat p /\ kapG 3 p = N.of_nat p /\ kapG 3 (2 * p + 4) = N.of_nat (2 * p + 6) /\
  kapG 1 (4 * p + 11) = N.of_nat (4 * p + 10) /\ kapG 1 (2 * p + 5) = N.of_nat (2 * p + 6) /\ debc (2 * p + 4) = 4%nat.
Proof.
  intro E. cbn [pk] in E.
  assert (HB : (m < 2)%nat -> statB p = true).
  { intro Hm. destruct m as [|[|m]]; [| |lia]; cbn in E.
    - replace p with 58%nat by lia. exact stat58.
    - replace p with 242%nat by lia. exact stat242. }
  destruct (Nat.lt_ge_cases m 2) as [Hm|Hm].
  - specialize (HB Hm). unfold statB in HB. repeat (apply andb_prop in HB as [HB ?]).
    repeat match goal with Hx : N.eqb _ _ = true |- _ => apply N.eqb_eq in Hx end.
    match goal with Hx : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in Hx end.
    repeat split; assumption.
  - clear HB. pose proof (LpN_eq m) as EL. pose proof (LpN_lin m) as Hl.
    split; [|split; [|split; [|split; [|split]]]].
    + rewrite (kapP_fam m 1 (S p) 1) by lia. rewrite tail1 by lia. lia.
    + rewrite (kapP_fam m 3 p 0) by lia. rewrite tail0. lia.
    + rewrite (kapE_m1 m (2 * p + 4)) by lia. lia.
    + rewrite (kapP_fam (S m) 1 (4 * p + 11) 1) by (try rewrite LpN_S; lia). rewrite tail1 by lia. lia.
    + rewrite (kapE_fam m 1 (2 * p + 5) 0) by lia. rewrite tail0. lia.
    + apply debc_blkN; [lia|]. apply (nbE_fam m 2 (2 * p + 4) 0); lia.
Qed.
Local Close Scope N_scope.
Theorem lciD_all m p : S p = pk (S m) -> lciD p = 0.
Proof.
  intro E. destruct (stats m p E) as (A & B & C & D & F & G). unfold lciD, k1, k3. rewrite A, B, C, D, F, G. lia.
Qed.
Theorem LCI_all m l : S (lp l) = pk (S m) -> cstOK (lp l) (lc l) = true -> LCI l = true.
Proof.
  intros E HC. apply (LCI_iff l); [cbn [pk] in E; lia | exact HC | exact (lciD_all m (lp l) E)].
Qed.
Theorem stepL_all m0 w l : lvSt l -> NumL l -> LockedL m0 l -> oddC (S m0) w l = true ->
  lvSt (nextO (S m0) l) /\ NumL (nextO (S m0) l) /\ LockedL (S m0) (nextO (S m0) l).
Proof.
  intros HS HN HLk HB. apply (stepL m0 w l HS HN HLk HB).
  destruct HN as (_ & _ & _ & HC). destruct HLk as (E & _). exact (LCI_all m0 l E HC).
Qed.
End lin3e69_lci.

Module lin3e69_easy.
Import lin3k_phi lin3b1_jump lin3d16_seeds lin3e19_cert lin3s7_blk lin3e22_chk lin3e65_const lin3e65_lock lin3e69_lci lin3e35_kap lin3e35_cst
 lin3e36_deb.
Local Open Scope Z_scope.
Lemma Qn_pk m0 p : S p = pk (S m0) -> (4 * p + 11)%nat = pk (S (S m0)).
Proof. cbn [pk Lp]. lia. Qed.
Lemma kOK_KfL p : (1 <= p)%nat -> kOK p (KfL p) = true.
Proof.
  intro Hp. pose proof (qKv_qK p Hp) as EQ. pose proof (lin3e17_law.qK_closed (p - 1)) as E.
  replace (S (S (p - 1))) with (S p) in E by lia. rewrite <- EQ in E.
  unfold kOK. cbv zeta. unfold KfL in *. cbn [EvF cwF qKv gBv cOvv] in *.
  rewrite Z.eqb_refl, !N.eqb_refl. cbn [andb]. rewrite !andb_true_r. apply Z.eqb_eq. exact E.
Qed.
Lemma debB_lv p : debB (2 * p + 4) = true.
Proof. apply debB_all. lia. Qed.
Lemma lvU m0 p : S p = pk (S m0) -> (0 <=? lin3s9_uo.UoQ (4 * p + 11) + zAk (S m0)) = true.
Proof.
  intro E. rewrite (Qn_pk m0 p E). cbn [pk]. apply Z.leb_le.
  set (Q := (46 * Lp (S m0) + 13)%nat). rewrite (UoQ_k Q ltac:(unfold Q; lia)).
  pose proof (kapG_le 3 Q) as H3. pose proof (LpN_lin Q) as HL. unfold k1, k3, LN_, zAk, aL.
  set (x := kapG 1 Q) in *. set (y := kapG 3 Q) in *. set (L := LpN Q) in *. clearbody x y L. lia.
Qed.
Lemma lvK m0 p : S p = pk (S m0) ->
  (lin3s9_uo.UoQ (4 * p + 11 - 1) - lin3s13_konst.KturnF13 (4 * p + 11 - 1) =? -4) = true.
Proof.
  intro E. replace (4 * p + 11 - 1)%nat with (4 * p + 10)%nat by lia. apply Z.eqb_eq.
  assert (E' : S (4 * p + 10) = pk (S (S m0))) by (rewrite <- (Qn_pk m0 p E); lia).
  destruct (stats (S m0) (4 * p + 10) E') as (A & B & _).
  rewrite (UoQ_k (4 * p + 10) ltac:(lia)). unfold lin3s13_konst.KturnF13. rewrite !SW13_k1, Z.shiftl_1_l, pow_L.
  unfold k1, k3, LN_. rewrite A, B. lia.
Qed.
Lemma LpN_16 n : (3 <= n)%nat -> (16 * N.of_nat n <= LpN n)%N.
Proof.
  intro H. induction n as [|n IH]; [lia|]. destruct (Nat.eq_dec n 2) as [->|Hn]; [cbn; lia|].
  rewrite LpN_S. specialize (IH ltac:(lia)). lia.
Qed.
Lemma lvG m0 p : S p = pk (S m0) -> (gBk (S m0) <=? lin3s2_train.pw2 (4 * p + 11)) = true.
Proof.
  intro E. rewrite (Qn_pk m0 p E). cbn [pk]. apply Z.leb_le.
  set (Q := (46 * Lp (S m0) + 13)%nat). unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l, pow_L.
  pose proof (LpN_16 Q ltac:(unfold Q; lia)) as HL. unfold gBk, aL.
  set (L := LpN Q) in *. clearbody L. lia.
Qed.
End lin3e69_easy.

Module lin3e69_seq.
Import lin3k_phi lin3b1_jump lin3d16_epk lin3d16_seeds lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step
 lin3e67_lock lin3e69_lci lin3e69_easy lin3e35_kap.
Local Open Scope N_scope.
Lemma blkN_low k : blkN (S k) (N.of_nat k) = repeat pD k ++ [pDp].
Proof.
  induction k as [|k IH]; [reflexivity|]. pose proof (LpN_lin (S k)).
  rewrite blkN_D by lia. replace (N.of_nat (S k) - 1) with (N.of_nat k) by lia. rewrite IH. reflexivity.
Qed.
Lemma fresh_word k n : (2 <= k)%nat -> N.of_nat n + 2 = 46 * LpN k + 15 ->
  blkN n (LpN n - 3) = repeat pA (n - (k + 3)) ++ [pC; pD; pB] ++ repeat pD (k - 1) ++ [pDp].
Proof.
  intros Hk E. pose proof (LpN_lin k) as Hl. set (r := (n - (k + 3))%nat).
  assert (En : n = (r + S (S (S k)))%nat) by (unfold r; lia). rewrite En.
  rewrite lin3e9_inst.blk_tops by (try rewrite !LpN_S; lia). f_equal.
  rewrite (blkN_C (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_D (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_B k) by (rewrite !LpN_S; lia).
  cbn [app]. do 3 f_equal. rewrite !LpN_S.
  destruct k as [|k']; [lia|].
  match goal with |- blkN (S k') ?x = _ => replace x with (N.of_nat k') by lia end.
  replace (S k' - 1)%nat with k' by lia. apply blkN_low.
Qed.
Lemma kapP_m1 k n : (2 <= k)%nat -> N.of_nat n + 2 = 46 * LpN k + 15 -> kapG 3 n = N.of_nat n + 1.
Proof.
  intros Hk E. unfold kapG. rewrite (fresh_word k n Hk E).
  rewrite lin3e9_inst.cellsW_repA, !lin3s7_blk.cellsW_app, lin3s7_blk.cellsW_rep. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl].
  pose proof (LpN_lin k). lia.
Qed.
Lemma Tv_repA r : Tv (repeat pA r) + 4 = 4 ^ N.of_nat (S r).
Proof.
  induction r as [|r IH]; [reflexivity|]. cbn [repeat Tv tdg]. rewrite repeat_length.
  rewrite (Nat2N.inj_succ (S r)), N.pow_succ_r'. lia.
Qed.
Lemma NF_repA' k : NF (repeat pA k).
Proof. induction k; [constructor|]. constructor; [reflexivity|assumption]. Qed.
Local Open Scope Z_scope.
Lemma EvF_fam k n : (2 <= k)%nat -> (N.of_nat n + 2 = 46 * LpN k + 15)%N ->
  Ev (blkN n (LpN n - 3)) = 4 ^ Z.of_nat (S n) - 46 * 4 ^ Z.of_nat (S k) - 4.
Proof.
  intros Hk E. rewrite (fresh_word k n Hk E). pose proof (LpN_lin k) as Hl.
  set (r := (n - (k + 3))%nat). destruct k as [|k']; [lia|]. replace (S k' - 1)%nat with k' by lia.
  replace (repeat pA r ++ [pC; pD; pB] ++ repeat pD k' ++ [pDp]) with ((repeat pA r ++ [pC; pD; pB] ++ repeat pD k') ++ [pDp])
    by (rewrite <- !app_assoc; reflexivity).
  rewrite Ev_app by (apply NF_app; split; [apply NF_repA'|]; apply NF_app; split; [repeat constructor | apply lin3e19_can.NF_repD]).
  change (Ev [pDp]) with (-4). rewrite !Tv_app, lin3e19_can.Tv_repD. change (Tv [pC; pD; pB]) with 72%N.
  rewrite !length_app, !repeat_length. cbn [length].
  pose proof (Tv_repA r) as ER.
  assert (ER' : Z.of_N (Tv (repeat pA r)) = 4 * 4 ^ Z.of_nat r - 4).
  { apply (f_equal Z.of_N) in ER. rewrite N2Z.inj_add, N2Z.inj_pow, nat_N_Z, Nat2Z.inj_succ, Z.pow_succ_r in ER by lia. lia. }
  rewrite !N2Z.inj_add, !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z, ER'. change (Z.of_N 4) with 4. change (Z.of_N 72) with 72. change (Z.of_N 0) with 0.
  replace (Z.of_nat (S n)) with (Z.of_nat r + Z.of_nat k' + 5) by (unfold r; lia).
  replace (Z.of_nat (3 + k')) with (Z.of_nat k' + 3) by lia. replace (Z.of_nat (S (S k'))) with (Z.of_nat k' + 2) by lia.
  rewrite !Z.pow_add_r by (clear - E Hk Hl r;lia). change (Z.of_nat 1) with 1. change (4 ^ 1) with 4. change (4 ^ 2) with 16. change (4 ^ 3) with 64. change (4 ^ 5) with 1024. ring.
Qed.
Theorem stats2 m0 p : (1 <= m0)%nat -> S p = pk (S m0) ->
  kapG 1 p = (N.of_nat p + 2)%N /\ kapG 3 (S p) = (N.of_nat p + 2)%N /\
  Ev (blkN (S p) (LpN (S p) - 3)) = 4 ^ Z.of_nat (S (S p)) - 46 * 4 ^ Z.of_nat (S m0) - 4.
Proof.
  intros Hm E. cbn [pk] in E. destruct (Nat.eq_dec m0 1) as [->|Hm1].
  - cbn in E. replace p with 242%nat by lia. split; [|split]; [apply N.eqb_eq|apply N.eqb_eq|apply Z.eqb_eq]; vm_cast_no_check (eq_refl true).
  - pose proof (LpN_eq m0) as EL. pose proof (LpN_lin m0) as Hl.
    split; [|split].
    + rewrite (kapP_fam m0 1 p 2) by lia. rewrite tail2 by lia. lia.
    + rewrite (kapP_m1 m0 (S p)) by lia. lia.
    + apply EvF_fam; lia.
Qed.
Section KS.
Variables (p : nat) (c : cst) (gA gB : Z).
Definition stepF (a b : Z) : bool :=
  let a' := stA p c a b in let b' := stB p c b a' in
  mok (cUA c) (cTA c) a a' && mok (cUB c) (cTB c) b b' &&
  (1 <=? WB p - cCB c - 3 * b) && (1 <=? WA p - cCA c - 3 * a') && (1 <=? WA p - cCA c - 3 * a).
Lemma kStop_S f a b k : kStop p c (S f) a b k = if stepF a b then kStop p c f (stA p c a b) (stB p c b (stA p c a b)) (S k) else k.
Proof. reflexivity. Qed.
Lemma kStop_val n : forall fuel j, (j <= n)%nat -> (n - j <= fuel)%nat ->
  (forall i, (j <= i < n)%nat -> stepF (zA p c gA gB i) (zB p c gA gB i) = true) ->
  stepF (zA p c gA gB n) (zB p c gA gB n) = false ->
  kStop p c fuel (zA p c gA gB j) (zB p c gA gB j) j = n.
Proof.
  induction fuel as [|f IH]; intros j Hj Hf Ht Hn.
  - cbn [kStop]. lia.
  - rewrite kStop_S. destruct (Nat.eq_dec j n) as [->|Hne].
    + rewrite Hn. reflexivity.
    + rewrite (Ht j ltac:(lia)). rewrite <- zA_S, <- zB_S. apply IH; [lia | lia | intros i Hi; apply Ht; lia | exact Hn].
Qed.
End KS.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Lemma lev_p : S p = pk (S m0). Proof. destruct HL as (E & _). exact E. Qed.
Lemma lev_pa : Z.of_nat p = 46 * a + 12.
Proof. pose proof lev_p as E. cbn [pk] in E. unfold aL. lia. Qed.
Lemma lev_a4 : 3 * a + 1 = 4 ^ Z.of_nat (S m0).
Proof. pose proof (lin3k_phi.Lp_Z m0). unfold aL. lia. Qed.
Lemma lev_L4 : 3 * L + 1 = 4 ^ Z.of_nat (S p).
Proof. pose proof (lin3e17_law.LpN_Z p). unfold LN_. lia. Qed.
Lemma lev_am : 4 * Z.of_nat m0 + 1 <= a.
Proof. pose proof (lin3d16_epk.Lp_ge4 m0). unfold aL. lia. Qed.
Lemma lev_Lp : 16 * Z.of_nat p <= L.
Proof. pose proof lev_pa. pose proof lev_am. pose proof (LpN_16 p ltac:(lia)). unfold LN_. lia. Qed.
Theorem levC : cUA c = 24 * L /\ cUB c = 6 * L - 2 /\ cCA c = 9 * Z.of_nat p + 14 /\ cCB c = 9 * Z.of_nat p + 14 /\
  cTA c = 3 * Z.of_nat p + 4 /\ cTB c = 3 * Z.of_nat p + 4 /\ cKd c = 2 * L - 3 * Z.of_nat p /\
  WA p = 24 * L + 8 /\ WB p = 6 * L + 2.
Proof.
  destruct HN as (Hp & _ & _ & HC). pose proof lev_p as E.
  destruct (stats m0 p E) as (A & B & _). destruct (stats2 m0 p Hm E) as (A2 & B2 & _).
  unfold cstOK in HC. repeat (apply andb_prop in HC as [HC ?]).
  repeat match goal with Hx : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in Hx end.
  repeat match goal with Hx : _ = _ ?f |- _ => rewrite <- Hx; clear Hx end.
  rewrite (UoQ_k (S p) ltac:(lia)), (UoQ_k p Hp), !cAN13_k, !TN13_k, (KdF13_k p Hp), WA_k, WB_k, LN_S.
  unfold k1, k3. rewrite A, B, A2, B2. repeat split; lia.
Qed.
Theorem z_closed i : 15 * zA p c gA gB i = - (3312 + 5760 * a) * 16 ^ Z.of_nat i - 678 - 2310 * a /\
  zB p c gA gB i = - 228 - 770 * a - 6 * L - 4 * zA p c gA gB i.
Proof.
  destruct levC as (EUA & EUB & ECA & ECB & _ & _ & _ & EWA & EWB).
  destruct HL as (_ & EgB & EgA). unfold gBk, zAk in *.
  induction i as [|i [IH1 IH2]].
  - change (zA p c gA gB 0) with (gA - cUA c). change (zB p c gA gB 0) with (gB - cUB c).
    change (16 ^ Z.of_nat 0) with 1. lia.
  - rewrite zB_S, zA_S. unfold stA, stB. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite ECA, ECB, EWA, EWB. set (E := 16 ^ Z.of_nat i) in *. set (za := zA p c gA gB i) in *. set (zb := zB p c gA gB i) in *.
    clearbody E za zb. split; lia.
Qed.
Lemma z_even i : Z.even (zA p c gA gB i) = true /\ Z.even (zB p c gA gB i) = true.
Proof.
  assert (HA : Z.even (zA p c gA gB i) = true).
  { induction i as [|i IH].
    - destruct HL as (_ & _ & EgA). change (zA p c gA gB 0) with (gA - cUA c). rewrite EgA. unfold zAk.
      replace (-266 - 538 * a) with (2 * (-133 - 269 * a)) by lia. rewrite Z.even_mul. reflexivity.
    - destruct (z_closed i) as [E1 _]. destruct (z_closed (S i)) as [E2 _].
      rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia.
      replace (zA p c gA gB (S i)) with (2 * (8 * zA p c gA gB i + 339 + 1155 * a)) by lia. rewrite Z.even_mul. reflexivity. }
  split; [exact HA|]. destruct (z_closed i) as [_ E2]. rewrite E2.
  replace (-228 - 770 * a - 6 * L - 4 * zA p c gA gB i) with (2 * (-114 - 385 * a - 3 * L - 2 * zA p c gA gB i)) by lia.
  rewrite Z.even_mul. reflexivity.
Qed.
Lemma pw_i i : (3 * a + 1) * 16 ^ Z.of_nat i = 4 ^ Z.of_nat (m0 + 1 + 2 * i).
Proof.
  rewrite lev_a4. replace (Z.of_nat (m0 + 1 + 2 * i)) with (Z.of_nat (S m0) + 2 * Z.of_nat i) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma step_true i : (2 * i + m0 + 5 <= p)%nat -> stepF p c (zA p c gA gB i) (zB p c gA gB i) = true.
Proof.
  intro Hi. destruct levC as (EUA & EUB & ECA & ECB & ETA & ETB & _ & EWA & EWB).
  unfold stepF. cbv zeta. rewrite <- zA_S, <- zB_S.
  destruct (z_closed i) as [A1 B1]. destruct (z_closed (S i)) as [A2 B2].
  destruct (z_even i) as [VA VB].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in A2 by lia.
  pose proof (pw_i i) as PW. pose proof lev_L4 as L4. pose proof lev_pa as Pa. pose proof lev_am as Am. pose proof lev_Lp as Lp16.
  assert (PB : 1024 * ((3 * a + 1) * 16 ^ Z.of_nat i) <= 3 * L + 1).
  { rewrite PW, L4. change 1024 with (4 ^ 5). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; (clear - Hi;lia). }
  assert (E1 : 1 <= 16 ^ Z.of_nat i) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (AE : a <= a * 16 ^ Z.of_nat i) by (clear - Am E1 Hi Hm L4 Lp16 Pa;nia).
  unfold mok. rewrite VA, VB, EUA, EUB, ECA, ECB, ETA, ETB, EWA, EWB.
  set (E := 16 ^ Z.of_nat i) in *. set (ae := a * E) in *.
  set (za := zA p c gA gB i) in *. set (zb := zB p c gA gB i) in *. set (za' := zA p c gA gB (S i)) in *. set (zb' := zB p c gA gB (S i)) in *.
  replace ((3 * a + 1) * E) with (3 * ae + E) in PB by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * (16 * E)) with (- 52992 * E - 92160 * ae) in A2 by (unfold ae; ring).
  clearbody E ae za zb za' zb'. clear PW VA VB.
  repeat (apply andb_true_intro; split); try reflexivity; apply Z.leb_le; lia.
Qed.
Lemma step_false i : (p <= 2 * i + m0 + 4)%nat -> stepF p c (zA p c gA gB i) (zB p c gA gB i) = false.
Proof.
  intro Hi. destruct levC as (EUA & EUB & ECA & ECB & ETA & ETB & _ & EWA & EWB).
  destruct (stepF p c (zA p c gA gB i) (zB p c gA gB i)) eqn:HS; [|reflexivity]. exfalso.
  unfold stepF in HS. cbv zeta in HS. repeat (apply andb_prop in HS as [HS ?]).
  match goal with Hx : mok (cUB c) _ _ _ = true |- _ => apply mok_ok in Hx; destruct Hx as (HB & _) end.
  destruct (z_closed i) as [A1 B1].
  pose proof (pw_i i) as PW. pose proof lev_L4 as L4. pose proof lev_pa as Pa. pose proof lev_am as Am. pose proof lev_a4 as A4.
  assert (PB : 3 * L + 1 <= 256 * ((3 * a + 1) * 16 ^ Z.of_nat i)).
  { rewrite PW, L4. change 256 with (4 ^ 4). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  assert (EA : a <= 16 ^ Z.of_nat i).
  { replace 16 with (4 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia.
    assert (4 ^ Z.of_nat (S m0) <= 4 ^ (2 * Z.of_nat i)) by (apply Z.pow_le_mono_r; lia). clear - A4 Am H2 Hi Hm Pa;lia. }
  rewrite ETB in HB.
  set (E := 16 ^ Z.of_nat i) in *. set (ae := a * E) in *.
  replace ((3 * a + 1) * E) with (3 * ae + E) in PB by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  set (za := zA p c gA gB i) in *. set (zb := zB p c gA gB i) in *.
  clearbody E ae za zb. lia.
Qed.
Theorem kOf_val : kOf l = ((p - m0 - 5) / 2 + 1)%nat.
Proof.
  pose proof lev_pa as Pa. pose proof lev_am as Am.
  unfold kOf, kStopF. change (gA - cUA c) with (zA p c gA gB 0). change (gB - cUB c) with (zB p c gA gB 0).
  set (n := ((p - m0 - 5) / 2 + 1)%nat).
  assert (Hn : (2 * n + m0 + 3 <= p /\ p <= 2 * n + m0 + 4)%nat).
  { unfold n. pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. pose proof (Nat.mod_upper_bound (p - m0 - 5) 2 ltac:(lia)). lia. }
  apply kStop_val; try lia.
  - intros i Hi. apply step_true. lia.
  - apply step_false. lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_seq.

Module lin3e69_stop.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e22_chk lin3e23_seq lin3e29_chain lin3e56_memo lin3e63_step lin3e65_const lin3e65_tp lin3e65_lock
 lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq lin3r14_win.
Local Open Scope Z_scope.
Fixpoint rp (x y : ps) (t : nat) : list ps := match t with O => [] | S t' => x :: y :: rp x y t' end.
Lemma rp_len x y t : length (rp x y t) = (2 * t)%nat.
Proof. induction t as [|t IH]; [reflexivity|]. cbn [rp length]. rewrite IH. lia. Qed.
Lemma rp_snoc x y t : rp x y (S t) = rp x y t ++ [x; y].
Proof. induction t as [|t IH]; [reflexivity|]. change (x :: y :: rp x y (S t) = (x :: y :: rp x y t) ++ [x; y]). rewrite IH. reflexivity. Qed.
Lemma rp_NF x y t : nfz x = true -> nfz y = true -> NF (rp x y t).
Proof. intros Hx Hy. induction t as [|t IH]; [constructor|]. cbn [rp]. constructor; [exact Hx|]. constructor; [exact Hy|exact IH]. Qed.
Lemma p4_2 t : (4 ^ N.of_nat (2 * t) = 16 ^ N.of_nat t)%N.
Proof. replace (N.of_nat (2 * t)) with (2 * N.of_nat t)%N by lia. rewrite N.pow_mul_r. reflexivity. Qed.
Lemma Tv_AD t : (5 * Tv (rp pA pD t) + 16 = 16 * 16 ^ N.of_nat t)%N.
Proof.
  induction t as [|t IH]; [reflexivity|]. cbn [rp Tv tdg length]. rewrite rp_len.
  replace (N.of_nat (S (S (2 * t)))) with (N.of_nat (2 * t) + 2)%N by lia.
  rewrite N.pow_add_r, p4_2. rewrite (Nat2N.inj_succ t), N.pow_succ_r'. change (4 ^ 2)%N with 16%N. lia.
Qed.
Lemma Tv_DB t : (15 * Tv (rp pD pB t) + 8 = 8 * 16 ^ N.of_nat t)%N.
Proof.
  induction t as [|t IH]; [reflexivity|]. cbn [rp Tv tdg length]. rewrite rp_len.
  replace (N.of_nat (S (2 * t))) with (N.of_nat (2 * t) + 1)%N by lia.
  rewrite N.pow_add_r, p4_2. rewrite (Nat2N.inj_succ t), N.pow_succ_r'. change (4 ^ 1)%N with 4%N. lia.
Qed.
Definition Vw (r : nat) : list ps := [pD; pA; pC] ++ rp pD pB r ++ [pD].
Definition Uw (t : nat) : list ps := [pC; pC] ++ rp pA pD t ++ [pA].
Lemma Tv_UV t r : (15 * Tv (Uw t ++ Vw r) + 32 = 1392 * 16 ^ N.of_nat (t + r + 2) + 80 * 16 ^ N.of_nat r)%N.
Proof.
  unfold Uw, Vw.
  replace (([pC; pC] ++ rp pA pD t ++ [pA]) ++ [pD; pA; pC] ++ rp pD pB r ++ [pD])
    with ([pC; pC] ++ rp pA pD (S t) ++ [pA; pC] ++ rp pD pB r ++ [pD]) by (rewrite rp_snoc, <- !app_assoc; reflexivity).
  rewrite !Tv_app, !length_app, !rp_len. cbn [length].
  change (Tv [pC; pC]) with 20%N. change (Tv [pA; pC]) with 52%N. change (Tv [pD]) with 0%N.
  pose proof (Tv_AD (S t)) as EA. pose proof (Tv_DB r) as EB.
  rewrite (Nat2N.inj_succ t), N.pow_succ_r' in EA.
  replace (N.of_nat (2 * S t + (2 + (2 * r + 1)))) with (N.of_nat (2 * t) + N.of_nat (2 * r) + 5)%N by lia.
  replace (N.of_nat (2 + (2 * r + 1))) with (N.of_nat (2 * r) + 3)%N by lia.
  replace (N.of_nat (2 * r + 1)) with (N.of_nat (2 * r) + 1)%N by lia.
  replace (N.of_nat (t + r + 2)) with (N.of_nat t + N.of_nat r + 2)%N by lia.
  rewrite !N.pow_add_r, !p4_2. change (4 ^ N.of_nat 1)%N with 4%N. change (4 ^ 1)%N with 4%N. change (4 ^ 3)%N with 64%N. change (4 ^ 5)%N with 1024%N. change (16 ^ 2)%N with 256%N.
  set (A := (16 ^ N.of_nat t)%N) in *. set (R := (16 ^ N.of_nat r)%N) in *.
  set (x := Tv (rp pA pD (S t))) in *. set (z := Tv (rp pD pB r)) in *. clearbody A R x z. nia.
Qed.
Definition dcb (w : list ps) : bool := forallb (fun x => match x with pD | pC | pB => true | _ => false end) w.
Lemma okb_dcb w : dcb w = true -> okb w = true /\ (valW w <= LpN (length w))%N.
Proof.
  induction w as [|x v IH]; intro H; [split; [reflexivity | cbn; lia]|].
  cbn [dcb forallb] in H. apply andb_prop in H as [Hx Hv]. destruct (IH Hv) as [O1 O2].
  pose proof (LpN_pos (length v)). cbn [okb valW length]. rewrite O1, LpN_S.
  destruct x; try discriminate; cbn [offp andb]; split; try reflexivity; lia.
Qed.
Lemma okb_DAC w : dcb w = true -> okb (pD :: pA :: pC :: w) = true.
Proof.
  intro H. destruct (okb_dcb w H) as [O1 O2]. pose proof (LpN_pos (length w)).
  cbn [okb valW length offp]. rewrite O1, LpN_S. cbn [andb]. rewrite andb_true_r. apply N.leb_le. lia.
Qed.
Lemma dcb_rp r w : dcb w = true -> dcb (rp pD pB r ++ w) = true.
Proof. intro H. induction r as [|r IH]; [exact H|]. cbn [rp app dcb forallb]. exact IH. Qed.
Lemma okb_Vw r : okb (Vw r) = true /\ okb (Vw r ++ [pB]) = true.
Proof.
  unfold Vw. split.
  - apply (okb_DAC (rp pD pB r ++ [pD])). apply dcb_rp. reflexivity.
  - replace (([pD; pA; pC] ++ rp pD pB r ++ [pD]) ++ [pB]) with (pD :: pA :: pC :: (rp pD pB r ++ [pD; pB])) by (cbn [app]; rewrite <- app_assoc; reflexivity).
    apply okb_DAC. apply dcb_rp. reflexivity.
Qed.
Lemma NF_Vw r : NF (Vw r) /\ NF (Vw r ++ [pB]).
Proof.
  assert (H : NF (Vw r)).
  { unfold Vw. apply NF_app. split; [repeat constructor|]. apply NF_app. split; [apply rp_NF; reflexivity | repeat constructor]. }
  split; [exact H|]. apply NF_app. split; [exact H | repeat constructor].
Qed.
Lemma low_win u v' : NF (pD :: v') ->
  lowW (Tv (u ++ pD :: v')) (S (length v')) = pD :: v' /\
  negb ((Tv (u ++ pD :: v') / 4 ^ N.of_nat (S (length v'))) mod 4 =? 3)%N = true.
Proof.
  intro H. pose proof (lowW_eq (S (length v')) u (pD :: v') H eq_refl) as E. split; [exact E|].
  cbn [lowW] in E. injection E as E1 _. apply negb_true_iff, N.eqb_neq. intro E3. assert (E1' : pairOf 3 = pD) by (rewrite <- E3; exact E1). discriminate.
Qed.
Lemma Tv_mod4 w : (Tv w mod 4 = 0)%N.
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [Tv]. rewrite Nat2N.inj_succ, N.pow_succ_r'.
  replace (tdg x * (4 * 4 ^ N.of_nat (length v)) + Tv v)%N with (Tv v + (tdg x * 4 ^ N.of_nat (length v)) * 4)%N by lia.
  rewrite N.Div0.mod_add. exact IH.
Qed.
Lemma mul_ge5 a E : 5 <= a -> 0 <= E -> 5 * E <= a * E.
Proof. intros. nia. Qed.
Lemma mul_ge1 a E : 0 <= a -> 1 <= E -> a <= a * E.
Proof. intros. nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation G := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Local Notation T := (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l)))).
Lemma kOf_par : (Nat.odd m0 = true -> (2 * k + m0 + 3 = p)%nat) /\ (Nat.even m0 = true -> (2 * k + m0 + 4 = p)%nat).
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. rewrite (kOf_val m0 l Hm HN HL).
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. pose proof (Nat.mod_upper_bound (p - m0 - 5) 2 ltac:(lia)) as D2.
  split; intro H.
  - apply Nat.odd_spec in H. destruct H as [j Ej]. lia.
  - apply Nat.even_spec in H. destruct H as [j Ej]. lia.
Qed.
Lemma kOf_ge2 : (2 <= k)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. rewrite (kOf_val m0 l Hm HN HL).
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. pose proof (Nat.mod_upper_bound (p - m0 - 5) 2 ltac:(lia)) as D2. lia.
Qed.
Lemma Skk : S kk = k. Proof. pose proof kOf_ge2. lia. Qed.
Lemma pw_k : (Nat.odd m0 = true -> 64 * ((3 * a + 1) * 16 ^ Z.of_nat k) = 3 * L + 1) /\
             (Nat.even m0 = true -> 256 * ((3 * a + 1) * 16 ^ Z.of_nat k) = 3 * L + 1).
Proof.
  destruct kOf_par as [Po Pe]. rewrite (pw_i m0 l Hm HN HL k), (lev_L4 m0 l Hm HN HL).
  split; intro H; [specialize (Po H); change 64 with (4 ^ 3) | specialize (Pe H); change 256 with (4 ^ 4)];
    rewrite <- Z.pow_add_r by lia; f_equal; lia.
Qed.
Lemma EvF_lv : EvF K = 4 * (3 * L + 1) - 46 * (3 * a + 1) - 4 /\ Z.of_N (cwF K) = Z.of_nat p + 2.
Proof.
  destruct (stats2 m0 p Hm (lev_p m0 l Hm HN HL)) as (_ & B & C). split.
  - unfold KfL. cbn [EvF]. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq, C, (lev_a4 m0 l Hm HN HL).
    pose proof (lev_L4 m0 l Hm HN HL) as L4. rewrite (Nat2Z.inj_succ (S p)), Z.pow_succ_r by lia. lia.
  - rewrite cwF_k. unfold k3. rewrite B. lia.
Qed.
Lemma G_val : 0 < 24 * L + zA p c gA gB k /\ Z.of_N G = 24 * L + zA p c gA gB k.
Proof.
  destruct (levC m0 l Hm HN HL) as (EUA & _). destruct (z_closed m0 l Hm HN HL k) as [A1 _].
  destruct pw_k as [Po Pe]. pose proof (lev_am m0 l Hm HN HL) as Am.
  assert (E1 : 1 <= 16 ^ Z.of_nat k) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (HP : 64 * ((3 * a + 1) * 16 ^ Z.of_nat k) <= 3 * L + 1).
  { destruct (Nat.odd m0) eqn:Ho; [rewrite (Po eq_refl); lia|].
    assert (He : Nat.even m0 = true) by (rewrite <- Nat.negb_odd, Ho; reflexivity). specialize (Pe He).
    assert (0 <= (3 * a + 1) * 16 ^ Z.of_nat k) by (apply Z.mul_nonneg_nonneg; lia). lia. }
  assert (H0 : 0 < 24 * L + zA p c gA gB k).
  { set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
    replace ((3 * a + 1) * E) with (3 * ae + E) in HP by (unfold ae; ring).
    replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
    assert (AE : a <= ae) by (unfold ae; apply mul_ge1; lia).
    set (za := zA p c gA gB k) in *. clearbody E ae za. lia. }
  split; [exact H0|]. unfold GsL. rewrite Skk, EUA. lia.
Qed.
Theorem T_val : T = - zA p c gA gB k - 138 * a - 42.
Proof.
  destruct G_val as [_ EG]. destruct EvF_lv as [EE _]. unfold TsZ. rewrite EG, EE.
  pose proof (lev_L4 m0 l Hm HN HL) as L4. rewrite (Nat2Z.inj_succ (S p)), Z.pow_succ_r by lia. lia.
Qed.
Theorem y_odd : Nat.odd m0 = true -> 15 * (T - 2 * 4 ^ Z.of_nat (S p)) = 1392 * 16 ^ Z.of_nat k + 48 + 240 * a.
Proof.
  intro Ho. rewrite T_val. destruct (z_closed m0 l Hm HN HL k) as [A1 _]. destruct pw_k as [Po _]. specialize (Po Ho).
  rewrite <- (lev_L4 m0 l Hm HN HL).
  set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
  replace ((3 * a + 1) * E) with (3 * ae + E) in Po by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  set (za := zA p c gA gB k) in *. clearbody E ae za. lia.
Qed.
Lemma leading_units y n j (b : N) : (j < n)%nat ->
  winOK (y + b * 4 ^ N.of_nat n) j = winOK y j.
Proof.
  intro H. rewrite <- (winOK_mod _ j n H), N.Div0.mod_add. apply winOK_mod, H.
Qed.
Theorem stopB_odd g : Nat.odd m0 = true -> (4100 <= g)%N ->
  lin3e29_chain.stopB p (m0 + 5) (m0 + 5) (m0 + 6) K G g = true.
Proof.
  intros Ho Hg. pose proof (y_odd Ho) as EY. destruct kOf_par as [Po _]. specialize (Po Ho).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  pose proof (lev_L4 m0 l Hm HN HL) as L4. destruct pw_k as [PK _]. specialize (PK Ho). destruct G_val as [G0 EG].
  apply Nat.odd_spec in Ho. destruct Ho as [j Ej].
  set (r := S j). set (t := (k - r - 2)%nat).
  assert (Ek : (t + r + 2 = k)%nat) by (unfold t, r; (clear - Am EY Ej Hm L4 PK Pa Po r;lia)).
  set (v1 := pA :: pC :: rp pD pB r ++ [pD]).
  assert (EV : Vw r = pD :: v1) by reflexivity.
  assert (Lv1 : S (length v1) = (m0 + 5)%nat) by (unfold v1; cbn [length]; rewrite length_app, rp_len; cbn [length]; unfold r; lia).
  assert (Lv2 : S (length (v1 ++ [pB])) = (m0 + 6)%nat) by (rewrite length_app; cbn [length]; lia).
  set (W := Uw t ++ Vw r).
  assert (ER : 16 ^ Z.of_nat r = 3 * a + 1).
  { rewrite A4. replace 16 with (4 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia. f_equal. unfold r. lia. }
  assert (EW : Z.of_N (Tv W) = TsZ p K G - 2 * 4 ^ Z.of_nat (S p)).
  { pose proof (Tv_UV t r) as E. fold W in E. rewrite Ek in E. apply (f_equal Z.of_N) in E.
    rewrite !N2Z.inj_add, !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z in E.
    change (Z.of_N 15) with 15 in E. change (Z.of_N 32) with 32 in E. change (Z.of_N 1392) with 1392 in E.
    change (Z.of_N 80) with 80 in E. change (Z.of_N 16) with 16 in E. rewrite ER in E. clear - E EY Ek Hm L4 W r t;lia. }
  assert (EYN : Z.to_N (TsZ p K G) = (Tv W + 2 * 4 ^ N.of_nat (S p))%N).
  { pose proof (lin3e29_chain.p4_Z (S p)) as P4. (clear - EW W r t; lia). }
  assert (Q7 : (0 <=? TsZ p K G) = true) by (apply Z.leb_le; lia).
  set (Y := Z.to_N (TsZ p K G)) in *.
  assert (Q8 : (8 * 4 ^ N.of_nat (S p) <=? 15 * Y)%N = true) by (apply N.leb_le; lia).
  assert (Q9 : (Y mod 4 =? 0)%N = true).
  { apply N.eqb_eq. rewrite EYN, pow4_S.
    replace (2 * (4 * 4 ^ N.of_nat p))%N with (2 * 4 ^ N.of_nat p * 4)%N by lia.
    rewrite N.Div0.mod_add. apply Tv_mod4. }
  assert (Q10 : (Y + 2 <? 4 * 4 ^ N.of_nat (S p))%N = true).
  { apply N.ltb_lt. pose proof (lin3e29_chain.p4_Z (S p)) as P4.
    set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
    replace ((3 * a + 1) * E) with (3 * ae + E) in PK by (unfold ae; ring).
    assert (AE1 : a <= ae) by (unfold ae; apply mul_ge1; (first [clear - E Pa r; lia | clear - E r; lia | lia])).
    clearbody E ae. lia. }
  destruct (low_win (Uw t) v1 ltac:(rewrite <- EV; apply NF_Vw)) as [W1 D1]. rewrite <- EV in W1, D1. fold W in W1, D1. rewrite Lv1 in W1, D1.
  assert (Q12 : okb (lowW (Tv W) (m0 + 5)) = true) by (rewrite W1; apply okb_Vw).
  assert (EW4 : (4 * Tv W + 8)%N = Tv (Uw t ++ pD :: (v1 ++ [pB]))).
  { replace (Uw t ++ pD :: (v1 ++ [pB])) with (W ++ [pB]) by (unfold W; rewrite EV, <- app_assoc; reflexivity).
    rewrite Tv_app. reflexivity. }
  destruct (low_win (Uw t) (v1 ++ [pB]) ltac:(change (pD :: v1 ++ [pB]) with ((pD :: v1) ++ [pB]); rewrite <- EV; apply NF_Vw)) as [W2 D2].
  rewrite <- EW4, Lv2 in W2, D2.
  assert (Q14 : okb (lowW (4 * Tv W + 8) (m0 + 6)) = true).
  { rewrite W2. change (pD :: v1 ++ [pB]) with ((pD :: v1) ++ [pB]). rewrite <- EV. apply okb_Vw. }
  assert (Q15 : (1 <=? G)%N = true) by (apply N.leb_le; clear - G0 EG;lia).
  assert (Q6 : (4 * N.of_nat (S (S p) + p) + 7 <=? 4 ^ N.of_nat (m0 + 5))%N = true).
  { apply N.leb_le. pose proof (lin3e29_chain.p4_Z (m0 + 5)) as P4.
    replace (Z.of_nat (m0 + 5)) with (Z.of_nat (S m0) + 4) in P4 by lia. rewrite Z.pow_add_r, <- A4 in P4 by (clear - Hm;lia). change (4 ^ 4) with 256 in P4. (clear - Pa P4;lia). }
  unfold lin3e29_chain.stopB. cbv zeta. fold Y. rewrite Q6, Q7, Q8, Q9, Q10, Q15, EYN.
  replace (4 * (Tv W + 2 * 4 ^ N.of_nat (S p)) + 8)%N
    with (4 * Tv W + 8 + 8 * 4 ^ N.of_nat (S p))%N by lia.
  rewrite !leading_units by lia. unfold winOK. rewrite D1, Q12, D2, Q14.
  replace (4100 <=? g)%N with true by (symmetry; apply N.leb_le; exact Hg).
  rewrite !andb_true_r. repeat (apply andb_true_intro; split); apply Nat.leb_le; (first [clear - Am Ek Pa Po r t; lia | clear - r; lia | clear - Am Pa r; lia | clear - Ek Po r t; lia | lia]).
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_stop.

Module lin3e69_size.
Import lin3b1_jump lin3e16_child lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_first lin3e29_chain lin3e29_m3 lin3e29_p4 lin3e56_memo
 lin3e63_step lin3e65_const lin3e65_child lin3e65_tp lin3e65_lock lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq lin3e69_stop.
Local Open Scope Z_scope.
Lemma pow16_15 n : exists q, 0 <= q /\ 16 ^ Z.of_nat n = 15 * q + 1.
Proof.
  induction n as [|n [q [Hq IH]]]; [exists 0; split; [lia|reflexivity]|].
  exists (16 * q + 1). rewrite Nat2Z.inj_succ, Z.pow_succ_r, IH by lia. lia.
Qed.
Lemma FF_16 n : FF (2 * n) = 16 ^ Z.of_nat (n + 1).
Proof. unfold FF. replace (Z.of_nat (2 * n + 2)) with (2 * Z.of_nat (n + 1)) by lia. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Theorem N15_div p c K gA gB k' : exists w, N15f p c K gA gB k' = 15 * w.
Proof.
  unfold N15f, UcR. replace (2 * p + 4)%nat with (2 * (p + 2))%nat by lia. rewrite FF_16.
  destruct (pow16_15 (p + 2 + 1)) as [q [_ E]]. rewrite E.
  set (Y := YgL p c K gA gB k' - 8 * Z.of_nat p - 30). set (A := Z.of_N (cwF K) + Z.of_N (GsL p c gA gB k') + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + 12 * Z.of_nat p + 51).
  set (B := Z.of_N (Fb2L p c K gA gB k') - 4). set (P := Z.of_nat (2 * (p + 2))).
  exists (22 * (15 * q * q + 2 * q) - 8 * (P + 3) * (15 * q + 1 + 1) - 2 * (15 * q + 1) * Y + A + B + 10 * q + 8 * Z.of_nat p + 28).
  clearbody Y A B P. ring.
Qed.
Lemma LN_all p c K gA gB k' : (15 * (N15f p c K gA gB k' / 15 + 6 - 6) =? N15f p c K gA gB k') = true.
Proof. destruct (N15_div p c K gA gB k') as [w E]. apply Z.eqb_eq. rewrite E. replace (15 * w) with (w * 15) by ring. rewrite Z.div_mul by lia. ring. Qed.
Lemma ucr_lb x F : 0 <= x -> 1000 * x <= F -> 1000 <= F -> 120 * x * (F + 1) + 127 <= 7 * (F * F).
Proof.
  intros H0 H1 H2. assert (1000 * (x * F) <= F * F) by nia. assert (1000 * F <= F * F) by nia.
  replace (120 * x * (F + 1)) with (120 * (x * F) + 120 * x) by ring. lia.
Qed.
Lemma sq_lb F Q : F = 4096 * Q -> 1 <= Q -> 16000 * Q <= F * F.
Proof. intros -> H. nia. Qed.
Lemma pow4_sq n : 16 ^ Z.of_nat n = 4 ^ Z.of_nat n * 4 ^ Z.of_nat n.
Proof. change 16 with (4 * 4). apply Z.pow_mul_l. Qed.
Lemma mul_le_bd x y b : 0 <= x -> 0 <= y -> y <= b -> 0 <= x * y /\ x * y <= x * b.
Proof. intros. split; nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation G := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Local Notation T := (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l)))).
Local Notation Sv := (EvES (lp l) (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))) + 2)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Lemma zk_rel : zA p c gA gB k = 16 * zA p c gA gB kk + 678 + 2310 * a /\ zB p c gA gB kk = - 228 - 770 * a - 6 * L - 4 * zA p c gA gB kk.
Proof.
  destruct (z_closed m0 l Hm HN HL kk) as [A1 B1]. destruct (z_closed m0 l Hm HN HL (S kk)) as [A2 _].
  rewrite (Skk m0 l Hm HN HL) in A2. split; [|exact B1].
  rewrite <- (Skk m0 l Hm HN HL) in A2 at 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r in A2 by lia.
  set (X := - (3312 + 5760 * a) * 16 ^ Z.of_nat kk) in *.
  replace (- (3312 + 5760 * a) * (16 * 16 ^ Z.of_nat kk)) with (16 * X) in A2 by (unfold X; ring).
  clearbody X. lia.
Qed.
Lemma T_bd : 0 <= T /\ T + 2 <= 8 * (3 * L + 1).
Proof.
  rewrite (T_val m0 l Hm HN HL). destruct (G_val m0 l Hm HN HL) as [G0 _].
  destruct (z_closed m0 l Hm HN HL k) as [A1 _]. pose proof (lev_am m0 l Hm HN HL) as Am.
  assert (E1 : 1 <= 16 ^ Z.of_nat k) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  assert (AE1 : a <= ae) by (unfold ae; apply mul_ge1; lia).
  set (za := zA p c gA gB k) in *. clearbody E ae za. lia.
Qed.
Lemma Q_bd : 3 * L + 1 <= Q /\ 2208 * a + 577 <= Q /\ 4 ^ Z.of_nat p * 4 = 3 * L + 1.
Proof.
  pose proof (lev_L4 m0 l Hm HN HL) as L4. pose proof (lev_Lp m0 l Hm HN HL) as Lp16. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in L4 by lia. rewrite pow4_sq.
  set (P4 := 4 ^ Z.of_nat p) in *. clearbody P4.
  assert (P4 * 4 <= P4 * P4) by nia. lia.
Qed.
Lemma Sv_bd : 273 * Q - 6 <= Sv /\ Sv <= 4370 * Q.
Proof.
  destruct T_bd as [T0 T1]. destruct Q_bd as (_ & _ & E4). unfold EvES.
  rewrite pow4_sq in *. set (P4 := 4 ^ Z.of_nat p) in *.
  destruct (mul_le_bd P4 (T + 2) (8 * (3 * L + 1)) ltac:(unfold P4; apply Z.pow_nonneg; lia) ltac:(lia) T1) as [U0 U1].
  replace (1920 * P4 * (T + 2)) with (1920 * (P4 * (T + 2))) by ring.
  replace (P4 * (8 * (3 * L + 1))) with (32 * (P4 * P4)) in U1 by (rewrite <- E4; ring).
  set (U := P4 * (T + 2)) in *. set (QQ := P4 * P4) in *. clearbody U QQ. lia.
Qed.
Lemma eEnd_val h : eEnd p c gA gB kk h = h + T - 30 * L - 218 * a - 72.
Proof.
  destruct (levC m0 l Hm HN HL) as (_ & _ & _ & ECB & _ & _ & _ & _ & EWB). destruct zk_rel as [R1 R2].
  pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold eEnd. rewrite (T_val m0 l Hm HN HL), EWB, ECB, R2, R1. lia.
Qed.
Lemma aSZ_val : aSZ p K G = Sv + 32 * L - T + 16.
Proof.
  destruct (G_val m0 l Hm HN HL) as [_ EG]. destruct (EvF_lv m0 l Hm HN HL) as [_ Ecw]. destruct HN as (Hp & _).
  pose proof (qKv_k p Hp) as Eq. pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (T_val m0 l Hm HN HL) as ET.
  unfold aSZ. rewrite Ecw, EG, N2Z.inj_add, N2Z.inj_mul. fold L. change (Z.of_N 6) with 6.
  set (q := Z.of_N (qKv K)) in *. set (za := zA p c gA gB k) in *. set (tt := T) in *. set (ss := Sv). clearbody q za tt ss. lia.
Qed.
Lemma Fb2_val : Z.of_N (Fb2L p c K gA gB kk) = Sv - 80 * a - 22 /\ 4100 <= Sv - 80 * a - 22.
Proof.
  destruct (levC m0 l Hm HN HL) as (_ & _ & _ & _ & _ & _ & EKd & _). destruct Sv_bd as [S0 _]. destruct Q_bd as (_ & Q1 & _).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  unfold Fb2L, FbE. rewrite eEnd_val, aSZ_val, EKd.
  set (ss := Sv) in *. set (qq := Q) in *. set (tt := T). clearbody ss qq tt. lia.
Qed.
Theorem Yg_val : YgL p c K gA gB kk = 80 * a + 28.
Proof. destruct Fb2_val as [E _]. unfold YgL, lin3e29_p4.YgZ. fold (Fb2L p c K gA gB kk). rewrite E. change (Z.of_nat 2) with 2. lia. Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_size.

Module lin3e72_lev.
Import lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_comp lin3d16_seeds lin3d25_window lin3e16_child lin3e19_cert lin3s7_blk lin3e15_psi lin3e69_lci
 lin3e69_seq lin3e35_kap lin3e35_cst lin3m3_reent.
Local Open Scope N_scope.
Lemma blkN_lowB j : blkN (S (S j)) (N.of_nat j) = repeat pD j ++ [pDp; pB].
Proof.
  induction j as [|j IH]; [reflexivity|]. pose proof (LpN_lin (S (S j))).
  rewrite blkN_D by lia. replace (N.of_nat (S j) - 1) with (N.of_nat j) by lia. rewrite IH. reflexivity.
Qed.
Lemma fresh_word2 k n : (2 <= k)%nat -> N.of_nat n + 2 = 46 * LpN k + 16 ->
  blkN n (LpN n - 3) = repeat pA (n - (k + 3)) ++ [pC; pD; pB] ++ repeat pD (k - 2) ++ [pDp; pB].
Proof.
  intros Hk E. pose proof (LpN_lin k) as Hl. set (r := (n - (k + 3))%nat).
  assert (En : n = (r + S (S (S k)))%nat) by (unfold r; lia). rewrite En.
  rewrite lin3e9_inst.blk_tops by (try rewrite !LpN_S; lia). f_equal.
  rewrite (blkN_C (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_D (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_B k) by (rewrite !LpN_S; lia).
  cbn [app]. do 3 f_equal. rewrite !LpN_S.
  destruct k as [|[|k']]; [lia|lia|].
  match goal with |- blkN (S (S k')) ?x = _ => replace x with (N.of_nat k') by lia end.
  replace (S (S k') - 2)%nat with k' by lia. apply blkN_lowB.
Qed.
Lemma kap3_p2 k n : (2 <= k)%nat -> N.of_nat n + 2 = 46 * LpN k + 16 -> kapG 3 n = N.of_nat n + 2.
Proof.
  intros Hk E. unfold kapG. rewrite (fresh_word2 k n Hk E).
  rewrite lin3e9_inst.cellsW_repA, !lin3s7_blk.cellsW_app, lin3s7_blk.cellsW_rep. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl].
  pose proof (LpN_lin k). lia.
Qed.
Local Open Scope Z_scope.
Lemma Ev_fresh2 k n : (2 <= k)%nat -> (N.of_nat n + 2 = 46 * LpN k + 16)%N ->
  Ev (blkN n (LpN n - 3)) = 4 ^ Z.of_nat (S n) - 46 * 4 ^ Z.of_nat (S k) - 8.
Proof.
  intros Hk E. rewrite (fresh_word2 k n Hk E). pose proof (LpN_lin k) as Hl.
  set (r := (n - (k + 3))%nat). destruct k as [|[|k']]; [lia|lia|]. replace (S (S k') - 2)%nat with k' by lia.
  replace (repeat pA r ++ [pC; pD; pB] ++ repeat pD k' ++ [pDp; pB]) with ((repeat pA r ++ [pC; pD; pB] ++ repeat pD k') ++ [pDp; pB])
    by (rewrite <- !app_assoc; reflexivity).
  rewrite Ev_app by (apply NF_app; split; [apply NF_repA'|]; apply NF_app; split; [repeat constructor | apply lin3e19_can.NF_repD]).
  change (Ev [pDp; pB]) with (-8). rewrite !Tv_app, lin3e19_can.Tv_repD. change (Tv [pC; pD; pB]) with 72%N.
  rewrite !length_app, !repeat_length. cbn [length].
  pose proof (Tv_repA r) as ER.
  assert (ER' : Z.of_N (Tv (repeat pA r)) = 4 * 4 ^ Z.of_nat r - 4).
  { apply (f_equal Z.of_N) in ER. rewrite N2Z.inj_add, N2Z.inj_pow, nat_N_Z, Nat2Z.inj_succ, Z.pow_succ_r in ER by lia. lia. }
  rewrite !N2Z.inj_add, !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z, ER'. change (Z.of_N 4) with 4. change (Z.of_N 72) with 72. change (Z.of_N 0) with 0.
  replace (Z.of_nat (S n)) with (Z.of_nat r + Z.of_nat k' + 6) by (unfold r; lia).
  replace (Z.of_nat (3 + k')) with (Z.of_nat k' + 3) by lia. replace (Z.of_nat (S (S (S k')))) with (Z.of_nat k' + 3) by lia.
  rewrite !Z.pow_add_r by (clear - E Hk Hl r;lia). change (Z.of_nat 2) with 2. change (4 ^ 2) with 16. change (4 ^ 3) with 64. change (4 ^ 6) with 4096. ring.
Qed.
Theorem statsE m0 p : (2 <= m0)%nat -> S p = pk (S m0) ->
  k1 (p - 1) = Z.of_nat p /\ k3 (p - 1) = Z.of_nat p - 2 /\ k1 p = Z.of_nat p + 2 /\ k3 p = Z.of_nat p /\
  k1 (S p) = Z.of_nat p /\ k3 (S p) = Z.of_nat p + 2 /\ k1 (S (S p)) = Z.of_nat p + 2 /\ k3 (S (S p)) = Z.of_nat p + 4 /\
  k1 (2 * p + 4) = 2 * Z.of_nat p + 4 /\ k3 (2 * p + 4) = 2 * Z.of_nat p + 6 /\ k1 (2 * p + 5) = 2 * Z.of_nat p + 6 /\
  debc (2 * p + 4) = 4%nat /\
  Ev (blkN (S (S p)) (LpN (S (S p)) - 3)) = 4 ^ Z.of_nat (p + 3) - 46 * 4 ^ Z.of_nat (S m0) - 8.
Proof.
  intros Hm E. destruct (stats m0 p E) as (A & B & C & _ & F & G). destruct (stats2 m0 p ltac:(clear - Hm;lia) E) as (A2 & B2 & _).
  cbn [pk] in E. pose proof (LpN_eq m0) as EL. pose proof (LpN_lin m0) as Hl.
  unfold k1, k3. rewrite A, B, C, F, A2, B2.
  rewrite (kapP_fam m0 1 (p - 1) 3) by lia. rewrite tail3 by lia.
  rewrite (kapP_fam m0 3 (p - 1) 1) by lia. rewrite tail1 by lia.
  rewrite (kapP_fam m0 1 (S (S p)) 0) by lia. rewrite lin3e35_kap.tail0.
  rewrite (kap3_p2 m0 (S (S p))) by lia.
  rewrite (kapE_fam m0 1 (2 * p + 4) 1) by lia. rewrite tail1 by lia.
  rewrite (Ev_fresh2 m0 (S (S p))) by lia.
  replace (Z.of_nat (S (S (S p)))) with (Z.of_nat (p + 3)) by lia.
  repeat split; (clear - E EL G Hl Hm;lia).
Qed.
Lemma SWN_k1 n : Z.of_nat (SWN n) = k1 n.
Proof. rewrite SWN_eq. apply SW_k1. Qed.
Lemma SWF_k1 n : Z.of_nat (lin3m2_rcfg.SWF n) = k1 n.
Proof. rewrite lin3m2_rcfg.SWF_eq. apply SW_k1. Qed.
Lemma UoN_k n : (1 <= n)%nat -> UoN n = 6 * LN_ n - 4 + k1 n - k3 n.
Proof. intro H. exact (UoN_gen n H). Qed.
Lemma c1N_k P : lin3d39_inst.c1N P = 2 * Z.of_nat P + k1 P + 4.
Proof. unfold lin3d39_inst.c1N. rewrite SWN_k1. reflexivity. Qed.
Lemma c1F_k P : lin3m2_rcfg.c1F P = 2 * Z.of_nat P + k1 P + 4.
Proof. unfold lin3m2_rcfg.c1F. change (dsum (dg (blkFast P (LpN P - 1)))) with (lin3m2_rcfg.SWF P). rewrite SWF_k1. reflexivity. Qed.
Lemma betaN_k P : lin3d39_inst.betaN P = k1 (S P) - 4 * k1 P - 6 * Z.of_nat P - 6.
Proof. unfold lin3d39_inst.betaN. rewrite !c1N_k. lia. Qed.
Lemma cAN_k P : lin3d39_inst.cAN P = 6 * Z.of_nat P + 8 + 3 * k1 P.
Proof. unfold lin3d39_inst.cAN, dN. rewrite betaN_k, !SWN_k1. lia. Qed.
Lemma TN_k P : TN P = 2 * Z.of_nat P + 2 + k1 P.
Proof. unfold TN. rewrite SWN_k1. lia. Qed.
Lemma pw2_k n : lin3s2_train.pw2 n = 6 * LN_ n + 2.
Proof. unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. apply pow_L. Qed.
Lemma KturnF_k n : lin3m2_rcfg.KturnF n = 6 * LN_ n - k1 (S n) + k1 n.
Proof. unfold lin3m2_rcfg.KturnF. rewrite Z.shiftl_1_l, pow_L, !SWF_k1. unfold LN_. lia. Qed.
Lemma KdC_k n : (1 <= n)%nat -> lin3s6_kd.KdC n = 2 * LN_ n - 2 * Z.of_nat n + 2 - k1 n.
Proof. intro H. exact (KdC_gen n H). Qed.
Lemma FcN_k Q : (1 <= Q)%nat -> FcN Q = - 12 * Z.of_nat Q - 17 - 4 * k1 Q.
Proof. intro H. rewrite (FcN_eq Q H), F_closed. unfold e. rewrite SW_k1. lia. Qed.
Lemma LpF_Z n : Z.of_N (lin3e0_fastphi.LpF n) = LN_ n.
Proof. rewrite lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma rlFresh_k Q : (1 <= Q)%nat ->
  Z.of_nat (lin3b1_jump.rl (enc (lin3e1b_fastphi2.phiONW2 Q (2 * lin3e0_fastphi.LpF Q - 2)))) = 6 * Z.of_nat Q + 11 + k3 Q.
Proof.
  intro H. rewrite (phiONW2_fresh Q H). pose proof (cO_gen Q H) as E. unfold lin3e16_child.cO in E.
  rewrite lin3d23_casc.s0N_eq, lin3d23_casc.phiON_eq in E. exact E.
Qed.
Lemma mRzF_k p e : (1 <= p)%nat ->
  lin3e55_chk.mRzF p e = 6 * LN_ p - 30 * Z.of_nat p - 61 - 15 * k1 (S p) - 15 * e.
Proof.
  intro Hp. unfold lin3e55_chk.mRzF, mReN, cstepN.
  rewrite (rlFresh_k (S p) ltac:(lia)), (UoN_k (S p) ltac:(lia)), betaN_k, (FcN_k (S (S p)) ltac:(lia)).
  rewrite N2Z.inj_mul, LpF_Z, tlen_t1, LN_S. change (Z.of_N 6) with 6. change (Z.of_nat 1) with 1.
  rewrite !Nat2Z.inj_succ. lia.
Qed.
End lin3e72_lev.
