(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb d20_to_d39_inst d27_to_e65_tail
 d28_to_d44_partial d40_to_r20_jumpc d42_to_e55_reent e22_to_e55_even e3_to_e25_win5 e56_to_e57_ev m1_to_m2_reent.
From L3 Require lin3e55_off.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e55_chk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d28_dd lin3d24_leftend lin3m2_reent
 lin3m3_reent lin3m3_beven lin3e0_fastphi lin3e19_cert lin3e23_body lin3e23_seq lin3e25_body lin3e55_even lin3e55_off.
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
End lin3e55_chk.

Module lin3e63_step.
Import lin3r_rules lin3b2_rle lin3b2_sim lin3d26_debris lin3e4_memo lin3d25_comp lin3e23_body lin3e23_seq lin3e25_body lin3e0_fastphi lin3m3_reent
 lin3e55_chk lin3e56_memo.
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
Record Par := mkPar { ptp : N; pnB : nat; pnA : nat }.
Section Map.
Variables (par : Par) (l : Lv).
Local Open Scope Z_scope.
Definition kOf : nat := kStopF (lp l) (lc l) (lgA l) (lgB l).
Definition isRe : bool :=
  match reentChk (S (lp l)) (GsF (lp l) (lc l) kOf (lgA l) (lgB l)) (6 * LpF (lp l)) (6 * LpF (lp l - 1)) with
  | Some _ => true | None => false end.
Definition reTok : N :=
  Z.to_N (3 + mRzF (lp l) (Z.of_N (GsF (lp l) (lc l) kOf (lgA l) (lgB l)) - lin3d25_window.UoN (S (lp l)))).
Definition reToks : list N := if isRe then [2%N; reTok] else [].
Definition d1Of : Z := Z.of_N (lgSB l) - lgB l - Z.of_N (nth 1 (lTkB l) 0%N).
Definition d2Of : Z := Z.of_N (nth 1 (lTkA l) 0%N) - Z.of_N (nth 3 (lTkB l) 0%N).
Definition nP : nat := 4 * lp l + 10.
Definition nC : cst := cstF nP.
Definition ngA : Z := cUA nC + 4 * (lgA l - cUA (lc l)) + 260.
Definition ngB : Z := 4 * lgB l - 1120.
Definition nNA : Z := WB nP - 2.
Definition nTkA : list N := [2%N; ptp par] ++ reToks ++ deb (lp l) (lc l) (lgA l) (lgB l) kOf ++ lTkA l.
Definition ngSB : N := Z.to_N (WA nP - cCA nC - 3 * zA nP nC ngA ngB 0).
Definition nTkB : list N :=
  [2%N; Z.to_N (Z.of_N ngSB - ngB - (4 * d1Of + 82)); 2%N; Z.to_N (Z.of_N (ptp par) - (4 * d2Of - 69))] ++ skipn 2 nTkA.
Definition nextLv : Lv := mkLv nP nC ngA ngB nNA nTkA nTkB ngSB (Z.to_N nNA) (pnB par) (pnA par).
Lemma next_gSA : Z.of_N (lgSA nextLv) = lNA nextLv.
Proof.
  cbn [nextLv lgSA lNA]. unfold nNA, WB.
  assert (2 ^ 1 <= 2 ^ Z.of_nat (2 * nP + 3)) by (apply Z.pow_le_mono_r; lia). lia.
Qed.
End Map.
Import lin3e3_memo.
Definition SideL (l : Lv) : Prop :=
  lvNum l /\ (1 <= Z.of_N (lgSB l))%Z /\ (lgB l <= Z.of_N (lgSB l))%Z /\ Z.of_N (lgSA l) = lNA l /\
  lin3s2_train.memOK (lp l) (DgF (lp l)) = true /\ lin3s2_train.memOK (S (lp l)) (DgF (S (lp l))) = true.
Lemma lb0_of c c' : c -[tm]->* c' -> LB c c' 0.
Proof. intro R. apply multistep_evstep_iff in R. destruct R as [t R]. exists t. split; [apply Nat.le_0_l|exact R]. Qed.
Theorem memoSt_tab l : lvSt l -> SideL l -> Forall MemoOK (lvTab l).
Proof.
  destruct l as [p c gA0 gB0 NA TkA TkB gSB gSA nB nA].
  unfold lvSt, SideL, lvNum, lvTab. cbn [lp lc lgA lgB lNA lTkA lTkB lgSB lgSA].
  intros (HKA & HKB & MA & MB & MB0) ((Hp & HgA & HgB & HC & EgS & HNA) & Hg1 & HBle & ESA & HMp & HMP).
  assert (H1 : (1 <= WA p - cCA c - 3 * zA p c gA0 gB0 0)%Z) by lia.
  pose proof (mA0_eq p c gA0 gB0 Hp HgA HgB HC H1) as EM.
  constructor; [|constructor; [|constructor]].
  -
    intro X. unfold certB. cbn [eq_ eL es eW eg eq' eL' es' eW' eg' ek].
    apply lb0_of. rewrite startW_den, den_S0. rewrite (member_end p TkB _ HMp), den_S0.
    pose proof (MB0 (N.to_nat gSB) (le_n _) (N.to_nat gSB) (den X 0inf) (ex_intro _ X eq_refl) (le_n _)) as R.
    replace (N.to_nat gSB - (S (mA p (Z.to_nat gA0) (Z.to_nat gB0) 0) - Z.to_nat gB0))%nat
      with (N.to_nat (Z.to_N gB0)) in R by lia.
    exact R.
  -
    intro X. unfold certA. cbn [eq_ eL es eW eg eq' eL' es' eW' eg' ek].
    apply lb0_of. rewrite startW_den, den_S0. rewrite <- app_assoc. rewrite (member_end (S p) TkA _ HMP).
    cbn [app]. rewrite den_S0.
    pose proof (MA (N.to_nat gSA) (den X 0inf) (ex_intro _ X eq_refl) ltac:(lia)) as R.
    replace (N.to_nat (Z.to_N gA0)) with (Z.to_nat gA0) by lia.
    exact R.
Qed.
Lemma lvChk_side scB scA nz tbl l : lvChk scB scA nz tbl l = true ->
  lvNum l /\ (1 <= Z.of_N (lgSB l))%Z /\ (lgB l <= Z.of_N (lgSB l))%Z /\
  lin3s2_train.memOK (lp l) (DgF (lp l)) = true /\ lin3s2_train.memOK (S (lp l)) (DgF (S (lp l))) = true.
Proof.
  intro H. pose proof (memoChk_num tbl _ _ _ _ _ _ _ _ _ _ _ nz H) as HN.
  unfold lvChk, memoChkT, numB, runB, runA in H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  end.
  repeat split; try assumption; try exact (proj1 HN); try apply HN; lia.
Qed.
Theorem step_any scB scA nz l l' : lvSt l -> SideL l -> lvChk scB scA nz (lvTab l) l' = true -> Z.of_N (lgSA l') = lNA l' ->
  lvSt l' /\ SideL l'.
Proof.
  intros HS HL H HE. pose proof (memoSt_tab l HS HL) as Ht.
  split; [exact (proj1 (lvChk_ok scB scA nz (lvTab l) l' Ht H))|].
  destruct (lvChk_side scB scA nz (lvTab l) l' H) as (A & B0 & B & C1 & D). unfold SideL. repeat split; try assumption; apply A.
Qed.
Theorem step scB scA nz par l : lvSt l -> SideL l -> lvChk scB scA nz (lvTab l) (nextLv par l) = true ->
  lvSt (nextLv par l) /\ SideL (nextLv par l).
Proof. intros HS HL H. exact (step_any scB scA nz l (nextLv par l) HS HL H (next_gSA par l)). Qed.
Theorem base scB scA nz l : lvChk scB scA nz [] l = true -> Z.of_N (lgSA l) = lNA l -> lvSt l /\ SideL l.
Proof.
  intros H HE. split; [exact (proj1 (lvChk_ok scB scA nz [] l (Forall_nil _) H))|].
  destruct (lvChk_side scB scA nz [] l H) as (A & B0 & B & C1 & D). unfold SideL. repeat split; try assumption; apply A.
Qed.
End lin3e63_step.
