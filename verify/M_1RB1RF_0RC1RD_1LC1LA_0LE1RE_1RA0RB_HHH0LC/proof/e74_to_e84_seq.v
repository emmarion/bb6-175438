(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert d26_to_e65_const d27_to_e65_tail d40_to_r20_jumpc e12_to_e17_bval e22_to_e55_even
 e25_to_e74_c0 e29_to_e67_alg e55_to_e63_step e56_to_e57_ev e67_to_e72_word e68_to_e71_cert e72_to_e74_stk e72_to_e76_stop.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e84_even.
Import lin3r_rules lin3c3_marker lin3d16_seeds lin3d25_train lin3d26_debris lin3d27_death lin3d38_level0 lin3e16_child lin3e23_body lin3e25_body
 lin3e57_fun lin3e65_const lin3e69_lci lin3e69_easy lin3e69_seq lin3e56_memo lin3e63_step lin3e67_step lin3e70_chk lin3e70_step lin3e70_real
 lin3e71_step lin3e72_run lin3e72_join lin3e73_lke lin3e70_next lin3e84_gen lin3e84_odd.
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
  { rewrite HAe, HBe. unfold tpzE, eBz, eAz, aL in *. clear - EQ Ep HtA3 Htp3 Pa;lia. }
  assert (PT : PreI K1 (pk (S (S m0))) (Z.to_N (tAzE l)) (a + 2) e).
  { pose proof (preI_even (Z.of_N (a + 2)) ltac:(unfold cFzE, eAz in *; lia)) as H. rewrite N2Z.id in H. exact H. }
  pose proof (pinch_gap (S m0) K1 (Z.to_N (tpzE (S m0) l)) (Z.to_N (tAzE l)) HK1 Htp3 HtA3 PA LBA HzA HGs a e G X PT) as R.
  rewrite EP in R.
  specialize (R ltac:(unfold e, cFzE, eAz in *; (clear - EGs EK Ha HtA3 Htp3 Pa;lia)) ltac:(unfold e, cFzE, eAz in *; (clear - EK EKd EQ EU0 Ep Ha HtA3 Htp3;lia)) HX).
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
  replace (Z.to_N (Z.of_N a - cFzE)) with (Z.to_N (e - Kturn p' - Kd p')) by (unfold e, cFzE, eAz; (clear - EK EKd EQ EU0 Ep Hp HtA3 Htp3;lia)).
  exact R.
Qed.
End Even.
End lin3e84_even.

Module lin3e74_run.
Import lin3e23_seq lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq lin3e56_memo lin3e56_k3 lin3e67_step lin3e70_step lin3e72_ind lin3e72_join
 lin3e74_cyc lin3e74_c0.
Lemma na0 : (lNA lv3 <=? WB (lp lv3) - 2) && (Z.of_N (lgSB lv3) <=? 16 ^ Z.of_nat (lp lv3)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma na_seq n : lNA (seqL n) <= WB (lp (seqL n)) - 2.
Proof.
  destruct n as [|n].
  - pose proof na0 as H. apply andb_prop in H as [H _]. apply Z.leb_le in H. exact H.
  - cbn [seqL]. destruct (Nat.even n); [unfold nextO | unfold nextE]; cbn [lNA lp]; lia.
Qed.
Lemma pw2_L q : lin3s2_train.pw2 q = 6 * LN_ q + 2.
Proof.
  unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. pose proof (lin3e17_law.LpN_Z q) as E. fold (LN_ q) in E.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E by lia.
  replace (Z.of_nat (2 * q + 3)) with (2 * Z.of_nat q + 3) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2 ^ 2) with 4. change (2 ^ 3) with 8. lia.
Qed.
Lemma gsb_seq n : Z.of_N (lgSB (seqL n)) <= 16 ^ Z.of_nat (lp (seqL n)).
Proof.
  destruct n as [|n].
  - pose proof na0 as H. apply andb_prop in H as [_ H]. apply Z.leb_le in H. exact H.
  - destruct (memo_seq_closed (S n)) as (_ & HN & HL & _).
    assert (E : Z.of_N (lgSB (seqL (S n))) = Z.of_N (Z.to_N (lin3s2_train.pw2 (S (lp (seqL (S n)))) + 1200 * aL (S (S n)) + 676))).
    { cbn [seqL]. destruct (Nat.even n); [unfold nextO | unfold nextE]; cbn [lgSB lp];
        replace (S (4 * lp (seqL n) + 10)) with (4 * lp (seqL n) + 11)%nat by lia; reflexivity. }
    rewrite E, pw2_L.
    pose proof (lev_L4 (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as L4.
    pose proof (P4_L (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as PL.
    pose proof (Q_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as QG.
    pose proof (P4_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as PG.
    pose proof (lev_am (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as Am.
    pose proof (lev_a4 (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as A4.
    pose proof (lev_pa (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as Pa.
    assert (AP : 3 * aL (S (S n)) + 1 <= 4 ^ Z.of_nat (lp (seqL (S n)))) by (rewrite A4; apply Z.pow_le_mono_r; lia).
    pose proof (lin3e17_law.LpN_Z (S (lp (seqL (S n))))) as E2. fold (LN_ (S (lp (seqL (S n))))) in E2.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia.
    set (qq := 16 ^ Z.of_nat (lp (seqL (S n)))) in *. set (pp := 4 ^ Z.of_nat (lp (seqL (S n)))) in *.
    set (l1 := LN_ (S (lp (seqL (S n))))) in *. set (l0 := LN_ (lp (seqL (S n)))) in *. set (aa := aL (S (S n))) in *.
    set (p4s := 4 ^ Z.of_nat (S (lp (seqL (S n))))) in *. clearbody qq pp l1 l0 aa p4s. lia.
Qed.
Section Run.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation K := (KfL (lp (seqL n))).
Theorem G0_seq : lin3e23_end.G0Z p K (S n + 2) = 6 * LN_ p - 298 * aL (S n) - 122.
Proof. exact (G0_val (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n)). Qed.
End Run.
End lin3e74_run.

Module lin3e84_seq.
Import lin3r_rules lin3c3_marker lin3d38_level0 lin3e22_chk lin3e23_body lin3e25_body lin3e65_const lin3e65_lock lin3e69_lci lin3e56_memo lin3e63_step
 lin3e67_step lin3e70_step lin3e72_ind lin3e74_cyc lin3e72_join lin3e74_c0 lin3e74_run lin3e84_odd lin3e84_even.
Definition pinchK (n : nat) : list N := skipn 2 (lTkA (seqL (S n))).
Definition tAS (n : nat) : Z := if Nat.even n then tAz (seqL n) else tAzE (seqL n).
Definition tpS (n : nat) : Z := tAS n + eBz (S (S n)) - eAz (S (S n)).
Definition cFS (n : nat) : Z :=
  tAS n + 8 * LN_ (lp (seqL (S n))) - 3 * Z.of_nat (lp (seqL (S n))) + 178 * aL (S (S n)) + 53.
Definition thrS (n : nat) : Z :=
  cFS n + EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2)) + 6 * Z.of_nat (lp (seqL (S n))) + 20.
Lemma lp_S n : lp (seqL (S n)) = (4 * lp (seqL n) + 10)%nat.
Proof. cbn [seqL]. destruct (Nat.even n); reflexivity. Qed.
Lemma odd_S n : Nat.even n = true -> Nat.odd (S n) = true.
Proof. intro H. rewrite Nat.odd_succ. exact H. Qed.
Lemma even_S n : Nat.even n = false -> Nat.even (S n) = true /\ (2 <= S n)%nat.
Proof.
  intro H. split.
  - rewrite Nat.even_succ. unfold Nat.odd. rewrite H. reflexivity.
  - destruct n as [|n]; [discriminate | lia].
Qed.
Theorem pinch_seq n (a : N) (G : nat) X : cFS n <= Z.of_N a -> Fin X ->
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  lin3e23_end.Start (lp (seqL (S n))) (map N.to_nat (lTkA (seqL (S n))))
    (Z.to_N (lin3e23_end.G0Z (lp (seqL (S n))) (KfL (lp (seqL (S n)))) (S (S n) + 2))) (Z.to_N (Z.of_N a - cFS n))
    (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. rewrite (G0_seq (S n)). pose proof (memo_seq_closed n) as HR.
  unfold cFS, tAS, pinchK in *. rewrite lp_S in *. cbn [seqL] in *.
  destruct (Nat.even n) eqn:En.
  - exact (pinch_odd (S n) (seqL n) ltac:(lia) (odd_S n En) HR a G X Ha HX).
  - destruct (even_S n En) as [He H2].
    exact (pinch_even (S n) (seqL n) H2 He HR a G X Ha HX).
Qed.
Theorem top_token n : lTkA (seqL (S n)) = 2%N :: Z.to_N (tpS n) :: pinchK n.
Proof.
  unfold pinchK, tpS, tAS. cbn [seqL]. destruct (Nat.even n); reflexivity.
Qed.
Theorem good0_iff n (a : N) : cFS n <= Z.of_N a ->
  (Good0 (S (S n)) (seqL (S n)) (Z.to_N (Z.of_N a - cFS n)) <-> thrS n <= Z.of_N a).
Proof.
  intro Ha. pose proof (memo_seq_closed (S n)) as HR.
  destruct (EV0_bd (S (S n)) (seqL (S n)) ltac:(lia) HR (na_seq (S n))) as [EB _].
  pose proof HR as (_ & HN & HL & _).
  pose proof (Q_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as QB.
  assert (P1 : 1 <= 4 ^ Z.of_nat (lp (seqL (S n)))) by (apply (Z.pow_le_mono_r 4 0); lia).
  unfold Good0, thrS.
  set (ev := EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2))) in *.
  set (qq := 16 ^ Z.of_nat (lp (seqL (S n)))) in *. set (pp := 4 ^ Z.of_nat (lp (seqL (S n)))) in *.
  clearbody ev qq pp. split; [intros [H1 H2] | intro H; split]; lia.
Qed.
Lemma pinchK_odd n : Nat.even n = true ->
  pinchK n = deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n)) ++ lTkA (seqL n).
Proof. intro E. unfold pinchK. cbn [seqL]. rewrite E. reflexivity. Qed.
Lemma pinchK_even n : Nat.even n = false ->
  pinchK n = [2%N; reTokE (seqL n)] ++ deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n)) ++ lTkA (seqL n).
Proof. intro E. unfold pinchK. cbn [seqL]. rewrite E. reflexivity. Qed.
Lemma cFS_odd n : Nat.even n = true ->
  cFS n = tAz (seqL n) + 8 * LN_ (4 * lp (seqL n) + 10) - 3 * Z.of_nat (4 * lp (seqL n) + 10) + 178 * aL (S (S n)) + 53.
Proof. intro E. unfold cFS, tAS. rewrite lp_S, E. reflexivity. Qed.
Lemma cFS_even n : Nat.even n = false ->
  cFS n = tAzE (seqL n) + 8 * LN_ (4 * lp (seqL n) + 10) - 3 * Z.of_nat (4 * lp (seqL n) + 10) + 178 * aL (S (S n)) + 53.
Proof. intro E. unfold cFS, tAS. rewrite lp_S, E. reflexivity. Qed.
Lemma thr_ge n : cFS n <= thrS n.
Proof.
  pose proof (memo_seq_closed (S n)) as HR.
  destruct (EV0_bd (S (S n)) (seqL (S n)) ltac:(lia) HR (na_seq (S n))) as [EB _].
  pose proof HR as (_ & HN & HL & _).
  pose proof (Q_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as QB.
  unfold thrS.
  set (ev := EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2))) in *.
  set (qq := 16 ^ Z.of_nat (lp (seqL (S n)))) in *. clearbody ev qq. lia.
Qed.
End lin3e84_seq.
