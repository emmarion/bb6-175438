From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3e22_chk lin3e23_seq lin3e29_chain lin3e56_memo lin3e63_step lin3e65_const lin3e65_tp lin3e65_lock lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Theorem stopB_odd g : Nat.odd m0 = true -> (4100 <= g)%N ->
  lin3e29_chain.stopB p (m0 + 5) (m0 + 5) (m0 + 6) K G g = true.
Proof.
  intros Ho Hg. pose proof (y_odd Ho) as EY. destruct kOf_par as [Po _]. specialize (Po Ho).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  pose proof (lev_L4 m0 l Hm HN HL) as L4. destruct pw_k as [PK _]. specialize (PK Ho). destruct G_val as [G0 EG].
  apply Nat.odd_spec in Ho. destruct Ho as [j Ej].
  set (r := S j). set (t := (k - r - 2)%nat).
  assert (Ek : (t + r + 2 = k)%nat) by (unfold t, r; lia).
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
    change (Z.of_N 80) with 80 in E. change (Z.of_N 16) with 16 in E. rewrite ER in E. lia. }
  assert (EYN : (Z.to_N (TsZ p K G) - 2 * 4 ^ N.of_nat (S p))%N = Tv W).
  { pose proof (lin3e29_chain.p4_Z (S p)) as P4. lia. }
  assert (E1 : 1 <= 16 ^ Z.of_nat k) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (Q7 : (0 <=? TsZ p K G) = true) by (apply Z.leb_le; lia).
  assert (Q8 : (2 * 4 ^ N.of_nat (S p) <=? Z.to_N (TsZ p K G))%N = true).
  { apply N.leb_le. pose proof (lin3e29_chain.p4_Z (S p)) as P4. lia. }
  assert (Q9 : (Tv W mod 4 =? 0)%N = true) by (apply N.eqb_eq, Tv_mod4).
  assert (Q10 : (Tv W + 2 <? 2 * 4 ^ N.of_nat (S p))%N = true).
  { apply N.ltb_lt. pose proof (lin3e29_chain.p4_Z (S p)) as P4.
    set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
    replace ((3 * a + 1) * E) with (3 * ae + E) in PK by (unfold ae; ring).
    assert (AE5 : 5 * E <= ae) by (unfold ae; apply mul_ge5; lia).
    assert (AE1 : a <= ae) by (unfold ae; apply mul_ge1; lia).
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
  assert (Q15 : (1 <=? G)%N = true) by (apply N.leb_le; lia).
  assert (Q6 : (4 * N.of_nat (S (S p) + p) + 7 <=? 4 ^ N.of_nat (m0 + 5))%N = true).
  { apply N.leb_le. pose proof (lin3e29_chain.p4_Z (m0 + 5)) as P4.
    replace (Z.of_nat (m0 + 5)) with (Z.of_nat (S m0) + 4) in P4 by lia. rewrite Z.pow_add_r, <- A4 in P4 by lia. change (4 ^ 4) with 256 in P4. lia. }
  unfold lin3e29_chain.stopB. cbv zeta. rewrite EYN, Q6, Q7, Q8, Q9, Q10, D1, Q12, D2, Q14, Q15.
  replace (4100 <=? g)%N with true by (symmetry; apply N.leb_le; exact Hg).
  rewrite !andb_true_r. repeat (apply andb_true_intro; split); apply Nat.leb_le; lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
