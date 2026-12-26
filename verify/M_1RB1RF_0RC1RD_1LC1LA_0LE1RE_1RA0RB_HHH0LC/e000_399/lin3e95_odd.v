From L3 Require lin3e0_fastphi lin3e19_can lin3e22_aend lin3r20_jumpc.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_ddj lin3e23_seq lin3e65_const lin3e65_tp lin3e65_lock lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e74_ctr lin3e72_word lin3e72_climb lin3e69_stop lin3e76_odd lin3e29_chain lin3e71_step lin3e15_cross lin3e9_unit lin3e77_real lin3e95_spec.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shp_rpCD n : shp 1 (rp pC pD n) = rp pA pC n /\ lastlo 1 (rp pC pD n) = 1.
Proof. induction n as [|n [IH1 IH2]]; [split; reflexivity|]. cbn [rp shp lastlo plo phi_ lin3e17_ddj.mkp]. rewrite IH1, IH2. split; reflexivity. Qed.
Lemma okGS_rpAC n : forall v l sl, okGS v = Some (l, sl) -> exists sl', okGS (rp pA pC n ++ v) = Some (LpN (2 * n + length v), sl').
Proof.
  induction n as [|n IH]; intros v l sl H.
  - exists sl. cbn [rp app Nat.mul Nat.add]. rewrite H, (okGS_len v l sl H). reflexivity.
  - destruct (IH v l sl H) as (s1 & E1). cbn [rp app okGS]. rewrite E1. cbn [okG1].
    set (L := LpN (2 * n + length v)). pose proof (LpN_pos (2 * n + length v)) as HL. fold L in HL.
    assert (E : (1 <=? s1 + 2 * L)%N = true) by (apply N.leb_le; lia). rewrite E.
    eexists. f_equal. f_equal. replace (2 * S n + length v) with (S (S (2 * n + length v))) by lia. rewrite !LpN_S. fold L. lia.
Qed.
Lemma LpN_ge4 n : (4 ^ N.of_nat n <= LpN n)%N.
Proof. pose proof (lin3e0_fastphi.LpN_q n) as E. rewrite Nat2N.inj_succ, N.pow_succ_r' in E. lia. Qed.
Lemma div3 (y q : N) : (3 * q <= y)%N -> (y < 4 * q)%N -> ((y / q) mod 4 = 3)%N.
Proof.
  intros H1 H2. assert (E : (y / q = 3)%N).
  { symmetry. apply (N.div_unique y q 3 (y - 3 * q)); lia. }
  rewrite E. reflexivity.
Qed.
Lemma div0 (y q : N) : (y < q)%N -> ((y / q) mod 4 = 0)%N.
Proof. intro H. rewrite N.div_small by exact H. reflexivity. Qed.
#[local] Set Default Proof Using "All".
Section OddSpec.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation a := (aL m0).
Local Notation Gs := (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l))).
Local Notation Fbs Fb0 := (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l)).
Local Notation P := (4 ^ Z.of_nat (lp l))%Z.
Local Notation E := (16 ^ Z.of_nat (kOf l))%Z.
Local Notation Y Fb0 := (YsZ (lp l) (KfL (lp l)) (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)))
                          (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l))).
Theorem Yodd_val Fb0 :
  (15 * Y Fb0 = 47040 * (P * P) - 167040 * (P * E) + 390 * P - 1044 * E + 1920 * a + 624)%Z.
Proof.
  pose proof HR as (_ & HN & HL & _). pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  destruct (FbK_val m0 l Hm HR 0 ltac:(lia) Fb0) as [EFb F41]. rewrite Nat.sub_0_r in EFb.
  assert (EG : Gs = GsL p c gA gB (Nat.pred k)).
  { unfold GsL. replace (S (Nat.pred k)) with k by lia. reflexivity. }
  rewrite EG. exact (Yo_val m0 l Hm Ho HN HL (Fbs Fb0) EFb).
Qed.
Theorem wJ_odd Fb0 : exists r M, S m0 = 2 * r /\ NF M /\ length M + (2 * r + 5) = 2 * p + 4 /\
  wJs p K Gs (Fbs Fb0) = pA :: M ++ oW r /\ Z.of_N (Tv (wJs p K Gs (Fbs Fb0))) = Y Fb0.
Proof.
  pose proof HR as (_ & HN & HL & _). pose proof (Yodd_val Fb0) as Y15.
  destruct (atomsO m0 l Hm Ho HN HL) as (A1 & E1 & A3 & A5 & A6 & A7).
  destruct (kOf_par m0 l Hm HN HL) as [KP _]. specialize (KP Ho).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  pose proof Ho as Ho'. apply Nat.odd_spec in Ho'. destruct Ho' as [r0 Er0]. set (r := S r0). assert (Em : (S m0 = 2 * r)%nat) by (unfold r; lia).
  assert (ER : (16 ^ Z.of_nat r = 3 * a + 1)%Z).
  { rewrite A4. change 16%Z with (4 ^ 2)%Z. rewrite <- Z.pow_mul_r by lia. f_equal. lia. }
  destruct (oV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  assert (P1 : (256 <= P)%Z) by (clear - A3 E1; lia).
  assert (M1 : (256 * (P * E) <= P * P)%Z).
  { replace (256 * (P * E))%Z with (P * (256 * E))%Z by ring. apply Z.mul_le_mono_nonneg_l; [clear - P1; lia | exact A3]. }
  assert (M2 : (256 * P <= P * P)%Z).
  { replace (256 * P)%Z with (P * 256)%Z by ring. apply Z.mul_le_mono_nonneg_l; [clear - P1; lia | exact P1]. }
  assert (M3 : (0 <= P * E)%Z) by (apply Z.mul_nonneg_nonneg; clear - P1 E1; lia).
  set (Yv := Y Fb0) in *.
  assert (EPP : (4 ^ Z.of_nat (2 * p + 5) = 1024 * (P * P))%Z).
  { replace (Z.of_nat (2 * p + 5)) with (Z.of_nat p + Z.of_nat p + 5)%Z by (clear; lia). rewrite !Z.pow_add_r by (clear; lia). change (4 ^ 5)%Z with 1024%Z. ring. }
  assert (HY3 : (3 * 4 ^ Z.of_nat (2 * p + 5) <= Yv)%Z).
  { rewrite EPP. set (pp := (P * P)%Z) in *. set (pe := (P * E)%Z) in *. set (p1 := P) in *. set (e1 := E) in *. clearbody pp pe p1 e1 Yv. clear - Y15 M1 M2 M3 A3 E1 A5 A6 P1. lia. }
  assert (HY1 : (Yv < 4 * 4 ^ Z.of_nat (2 * p + 5))%Z).
  { rewrite EPP. set (pp := (P * P)%Z) in *. set (pe := (P * E)%Z) in *. set (p1 := P) in *. set (e1 := E) in *. clearbody pp pe p1 e1 Yv. clear - Y15 M1 M2 M3 A3 E1 A5 A6 P1. lia. }
  assert (HY0 : (0 <= Yv)%Z) by (pose proof (Z.pow_nonneg 4 (Z.of_nat (2 * p + 5)) ltac:(lia)); lia).
  assert (HC : (Z.to_N Yv mod 4 ^ N.of_nat (S (2 * r + 5)))%N = Tv (oW r)).
  { apply cong_mod; [exact HY0 | apply oW_len |].
    pose proof (oW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : (4 ^ Z.of_nat (S (2 * r + 5)) = 4096 * 16 ^ Z.of_nat r)%Z).
    { replace (Z.of_nat (S (2 * r + 5))) with (2 * Z.of_nat r + 6)%Z by (clear; lia). rewrite Z.pow_add_r, Z.pow_mul_r by (clear; lia). change (4 ^ 2)%Z with 16%Z. change (4 ^ 6)%Z with 4096%Z. ring. }
    replace (15 * (Yv - Z.of_N (Tv (oW r))))%Z with
      (P * (47040 * P - 167040 * E + 390) + (- 261) * (4 * E) + (-6) * 4 ^ Z.of_nat (S (2 * r + 5)))%Z.
    2: { rewrite EP, ER. replace (P * (47040 * P - 167040 * E + 390))%Z with (47040 * (P * P) - 167040 * (P * E) + 390 * P)%Z by ring.
         rewrite ER in HT. set (TV := Z.of_N (Tv (oW r))) in *.
         set (pp := (P * P)%Z) in *. set (pe := (P * E)%Z) in *. set (p1 := P) in *. set (e1 := E) in *. set (aa := a) in *.
         clearbody TV pp pe p1 e1 aa Yv. clear - Y15 HT. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|].
    - apply Z.divide_mul_l. apply p4_dvd. clear - Em KP Pa Am K2. lia.
    - apply Z.divide_mul_r. rewrite p16_4.
      replace (4 * 4 ^ Z.of_nat (2 * k))%Z with (4 ^ Z.of_nat (S (2 * k)))%Z by (rewrite (Nat2Z.inj_succ (2 * k)), Z.pow_succ_r by (clear; lia); reflexivity).
      apply p4_dvd. clear - Em KP Pa Am K2. lia.
    - apply Z.divide_mul_r. apply Z.divide_refl. }
  assert (NW : NF (oW r)) by (rewrite EW; apply NF_app; split; [repeat constructor | exact NV]).
  assert (Hsz : (2 * r + 5 <= 2 * p + 4)%nat) by (clear - Em KP K2; lia).
  destruct (lin3e19_can.lowW_hi (2 * p + 4 - (2 * r + 5)) (2 * r + 5) (Z.to_N Yv)) as [M EM].
  replace (2 * p + 4 - (2 * r + 5) + (2 * r + 5))%nat with (2 * p + 4)%nat in EM by lia.
  assert (Elow : lowW (Z.to_N Yv) (2 * r + 5) = oW r).
  { rewrite (lin3r20_jumpc.lowW_mod (Z.to_N Yv) (2 * r + 5)), HC. exact (lowW_eq (2 * r + 5) [] (oW r) NW (oW_len r)). }
  rewrite Elow in EM.
  exists r, M. split; [exact Em|].
  assert (NM : NF M).
  { pose proof (lin3r20_jumpc.NF_lowW (Z.to_N Yv) (2 * p + 4)) as H. rewrite EM in H. apply NF_app in H. tauto. }
  split; [exact NM|]. split; [|split].
  - pose proof (lowW_length (Z.to_N Yv) (2 * p + 4)) as H. rewrite EM, length_app, oW_len in H. exact H.
  - unfold wJs. fold Yv. replace (2 * p + 5)%nat with (S (2 * p + 4)) by lia. rewrite lowW_S, EM. f_equal.
    replace (S (2 * p + 4)) with (2 * p + 5)%nat by lia.
    rewrite div3; [reflexivity| |].
    + apply N2Z.inj_le. rewrite N2Z.inj_mul, p4_NZ, Z2N.id by exact HY0. exact HY3.
    + apply N2Z.inj_lt. rewrite N2Z.inj_mul, p4_NZ, Z2N.id by exact HY0. exact HY1.
  - unfold wJs. fold Yv. pose proof (lin3r20_jumpc.Tv_lowW (Z.to_N Yv) (2 * p + 5)) as H.
    assert (Hx4 : (Z.to_N Yv mod 4)%N = 0%N).
    { pose proof (mod_pow_le (Z.to_N Yv) 1 (S (2 * r + 5)) ltac:(clear; lia)) as H4. rewrite HC in H4. change (4 ^ N.of_nat 1)%N with 4%N in H4.
      rewrite <- H4. apply Tv_mod4. }
    rewrite Hx4, N.add_0_r in H. rewrite H, N.mod_small; [apply Z2N.id; exact HY0|].
    apply N2Z.inj_lt. rewrite p4_NZ, Z2N.id by exact HY0. rewrite Nat2Z.inj_succ, Z.pow_succ_r by (clear; lia). exact HY1.
Qed.
Definition ZfO (Fb0 : N) : list ps := shp 0 (tl (wJs p K Gs (Fbs Fb0))) ++ [pB].
Theorem spec_odd Fb0 :
  specO m0 l Fb0 = Some ((FO (2 * p + 5) tE, stOf (2 * p + 5) false (idx (ZfO Fb0)), Z.to_N (cntZ p K Gs (Fbs Fb0)) + 3), 4)%N /\
  okG (ZfO Fb0) /\ (1 <= idx (ZfO Fb0))%N /\ length (ZfO Fb0) = 2 * p + 5 /\ NF (ZfO Fb0) /\
  (Ev (ZfO Fb0) = 2 * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y Fb0)%Z /\
  lin3s7_blk.cellsW (ZfO Fb0) = lin3s7_blk.cellsW (wJs p K Gs (Fbs Fb0)).
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (wJ_odd Fb0) as (r & M & Em & NM & LM & EJ & ETv).
  destruct (kOf_par m0 l Hm HN HL) as [KP _]. specialize (KP Ho). pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  destruct (oV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & _).
  assert (NW : NF (oW r)) by (rewrite EW; apply NF_app; split; [repeat constructor | exact NV]).
  set (d := lastlo 0 M).
  destruct (shp_rpCD (S r)) as [S1 S2].
  assert (Esh : shp 0 (M ++ oW r) = (shp 0 M ++ [lin3e17_ddj.mkp d 0]) ++ ([pD; pB] ++ rp pA pC (S r))).
  { rewrite lin3e22_aend.shp_app. fold d. unfold oW. cbn [app shp plo phi_]. rewrite S1.
    rewrite <- app_assoc. f_equal. }
  assert (Ela : lastlo 0 (M ++ oW r) = 1).
  { rewrite lin3e22_aend.lastlo_app. fold d. unfold oW. cbn [app lastlo plo]. exact S2. }
  destruct (okGS_rpAC (S r) [pB] 5%N 0%N eq_refl) as (s1 & E1).
  set (L := LpN (2 * S r + length [pB])) in *. pose proof (LpN_pos (2 * S r + length [pB])) as HLp. fold L in HLp.
  assert (EV : okGS (([pD; pB] ++ rp pA pC (S r)) ++ [pB]) = Some (4 * (4 * L + 1) + 1, s1 + L - 1 + 3 * (4 * L + 1))%N).
  { rewrite <- app_assoc. cbn [app okGS]. rewrite E1. reflexivity. }
  assert (WS2 : (4 * N.of_nat (2 * p + 5) + 7 <= 4 ^ N.of_nat (m0 + 5))%N).
  { apply N2Z.inj_le. rewrite N2Z.inj_add, N2Z.inj_mul, p4_NZ, nat_N_Z.
    replace (Z.of_nat (m0 + 5)) with (Z.of_nat (S m0) + 4)%Z by (clear; lia).
    rewrite Z.pow_add_r, <- A4 by (clear; lia). change (4 ^ 4)%Z with 256%Z. cbn [Z.of_N]. clear - Pa Am. lia. }
  assert (HU : (N.of_nat (length (shp 0 M ++ [lin3e17_ddj.mkp d 0])) <= s1 + L - 1 + 3 * (4 * L + 1))%N).
  { rewrite length_app, shp_length. cbn [length].
    pose proof (LpN_ge4 (2 * S r + length [pB])) as G4. fold L in G4. cbn [length] in G4.
    replace (2 * S r + 1)%nat with (m0 + 3 + 1)%nat in G4 by (clear - Em; lia).
    replace (m0 + 5)%nat with (S (m0 + 3 + 1)) in WS2 by (clear; lia). rewrite Nat2N.inj_succ, N.pow_succ_r' in WS2.
    clear - G4 WS2 LM. lia. }
  assert (NJ : NF (pA :: M ++ oW r)) by (constructor; [reflexivity | apply NF_app; split; assumption]).
  assert (LJ : S (length (M ++ oW r)) = 2 * p + 5) by (rewrite length_app, oW_len; lia).
  destruct (spec_gen (2 * p + 5) pA (M ++ oW r) (Z.to_N (cntZ p K Gs (Fbs Fb0))) _ _ _ _ NJ LJ Ela Esh EV HU)
    as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  unfold ZfO. rewrite EJ. cbn [tl].
  split; [unfold specO; rewrite EJ; exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [exact X5|]. split.
  - cbn [phi_ plo Z.of_nat] in X6. rewrite <- EJ, ETv in X6.
    replace (2 * p + 6)%nat with (S (2 * p + 5)) by lia. lia.
  - cbn [phi_ plo N.of_nat] in X7. change (N.pos (Pos.of_succ_nat 0)) with 1%N in X7. lia.
Qed.
End OddSpec.
