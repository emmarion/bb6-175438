(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c4_to_e30_gen d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late e0_to_e0_fastphi e15_to_e17_bval
 e17_to_e54_endl e19_to_e29_pass e21_to_e196_balance e22_aend_to_aend e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e50_to_e54_e3end e56_to_e71_step
 e56_to_e84_odd e63_to_e72_lev e68_to_e70_alg e72_climb_to_climb e72_to_e76_num e74_to_e91_irr e77_to_e95_spec e83_to_e105_model e9_to_e16_pi r_to_t_count.
From L3 Require lin3e76_res lin3e95_wake.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e77_real.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d24_leftend lin3d26_debris lin3e21_chk lin3s7_blk lin3e23_body lin3e23_seq
 lin3e19_land lin3e65_lock lin3e35_kap lin3e55_off lin3e56_memo lin3e63_step lin3e55_chk lin3e76_stop lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res
 lin3e36_resK lin3e29_chain lin3e16_res lin3e21_res lin3e71_step lin3e50_sweep lin3e51_wakef lin3e58_eb lin3e77_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stk_nil D : stk D = [] -> D = [].
Proof. unfold stk. intro H. destruct D as [|d D]; [reflexivity|]. cbn [map rev] in H. destruct (rev (map (fun x => x + 2) D)); discriminate. Qed.
Lemma WOv_fzB P X : 1 <= P -> lin3m2_ahalf.WOv (S P) *> X = fzB P X.
Proof. intro HP. unfold lin3m2_ahalf.WOv. rewrite Str_app_assoc, <- lin3b1_jump.rs_flat. exact (wov_fzB P X HP). Qed.
Lemma last_chunk ka nn : 3 <= ka -> fitsK ka nn ->
  rnd (Wk (P0K ka) (dK ka) (G0K ka) nn) = (blk (S (P0K ka)) (rk (P0K ka) (dK ka) (G0K ka) nn), false, true) /\
  rk (P0K ka) (dK ka) (G0K ka) nn < Lp (S (P0K ka)).
Proof.
  intros Hk Hfit. pose proof Hfit as [H1 _].
  destruct (lin3e21_chk.resB_e19 (P0K ka) (ka + 3) (ka + 3) (dK ka) (G0K ka) nn (nn - 1) (kcK ka) (resB_ok ka nn Hk Hfit) (nn - 1) (le_n _))
    as (_ & Ch & _).
  replace (S (nn - 1)) with nn in Ch by lia.
  destruct Ch as (Ha & Hr & _). split; assumption.
Qed.
#[local] Set Default Proof Using "All".
Section OddEnd.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation nn := (kOf l - i0K (m0 + 2) - 1)%nat.
Local Notation Gs := (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l))).
Local Notation Fbs Fb0 := (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l)).
Local Notation P0 := (P0K (m0 + 2)).
Local Notation rhoa := (rk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2) - 1)).
Local Notation na := (nk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2) - 1)).
Local Notation Wa := (Wk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2) - 1)).
Definition LbotO : side := ls 0inf (lin3d26_debris.dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ lin3d24_leftend.KA).
Definition specO (Fb0 : N) : option (rst * N) :=
  specSt (2 * p + 5) (wJs p K Gs (Fbs Fb0)) (Z.to_N (cntZ p K Gs (Fbs Fb0))).
Theorem end_odd Fb0 st cs Ktop W0 r0 g Z :
  specO Fb0 = Some (st, cs) ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true -> (N.to_nat cs <= 3 * rhoa + na + 6)%nat ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LOd m0 l Fb0) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden st LbotO ([S0]^^(3 * rhoa + na + 6 - N.to_nat cs) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros HS HK HW Hc HZ. pose proof HR as (_ & HN & HL & _).
  destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _).
  destruct (last_chunk ka nn ltac:(lia) FT) as [Ha Hr].
  unfold specO in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  destruct (stk (dg (wJs p K Gs (Fbs Fb0)))) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|].
  pose proof (end_turn (S P0) Wa rhoa na (2 * p + 5) _ s K' _ st cs LbotO Ktop W0 r0 g Z HK HW Ha Hr Es HS Hc HZ) as X.
  rewrite (WOv_fzB P0) in X by (rewrite (P0K_real m0 l Hm HN HL); lia).
  unfold LOd, LO, firstToks. rewrite Es. cbn [resN]. rewrite Z_N_nat in X. exact X.
Qed.
End OddEnd.
Section EvenEnd.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation k := (kOf l).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation nn := (kOf l - i0K (m0 + 2))%nat.
Local Notation P0 := (P0K (m0 + 2)).
Local Notation rhoa := (rk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2))).
Local Notation na := (nk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2))).
Local Notation Wa := (Wk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2))).
Local Notation G1 Fb := (G1F (lp l) (ost2 (oE l Fb))).
Local Notation F2 Fb := (Fb2F (lp l) (ost3 (oE l Fb))).
Definition LbotE (Fb : N) : side :=
  ls (LAZ p k (lgA l) (lgB l) KAc) [2; 3 + Z.to_nat (mRzF p (oe (oE l Fb)))]%nat.
Definition specE (Fb : N) : option (rst * N) :=
  specSt (S (S p) + p + 3) (wJF (S (S p)) p (G1 Fb) (F2 Fb)) (Z.to_N (cntF (S (S p)) p (G1 Fb) (F2 Fb))).
Local Opaque Z.to_nat N.to_nat Z.to_N lin3m2_ahalf.cOv lin3e35_kap.P0K.
Theorem end_even Fb st cs Ktop W0 r0 g Z :
  specE Fb = Some (st, cs) ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true -> (N.to_nat cs <= 3 * rhoa + na + 6)%nat ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden st (LbotE Fb) ([S0]^^(3 * rhoa + na + 6 - N.to_nat cs) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros HS HK HW Hc HZ. pose proof HR as (_ & HN & HL & _).
  destruct (fits_even m0 l Hm He HN HL) as (FT & _).
  destruct (last_chunk ka nn ltac:(lia) FT) as [Ha Hr].
  unfold specE in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  destruct (stk (dg (wJF (S (S p)) p (G1 Fb) (F2 Fb)))) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|].
  pose proof (end_turn (S P0) Wa rhoa na (S (S p) + p + 3) _ s K' _ st cs (LbotE Fb) Ktop W0 r0 g Z HK HW Ha Hr Es HS Hc HZ) as X.
  rewrite (WOv_fzB P0) in X by (rewrite (P0K_real m0 l ltac:(lia) HN HL); lia).
  unfold LE, toksF. rewrite Es. cbn [resN]. rewrite Z_N_nat in X. exact X.
Qed.
Local Transparent Z.to_nat N.to_nat Z.to_N lin3m2_ahalf.cOv lin3e35_kap.P0K.
End EvenEnd.
#[local] Unset Default Proof Using.
Definition rkN (P : nat) (d G0 : N) (k : nat) : N := valW (lin3e21_res.Bk P d G0 k).
Definition nkN (P : nat) (d G0 : N) (k : nat) : N :=
  (3 + (3 * (lin3e21_pass.s0N P - (valW (lin3e21_res.wk P d G0 k) + lin3e19_land.offO P (lin3e19_can.hOf P (lin3e21_res.Yk P d G0 k)))) + 2))%N.
Definition gapEnd (ka nn : nat) (cs : N) : N := (3 * rkN (P0K ka) (dK ka) (G0K ka) nn + nkN (P0K ka) (dK ka) (G0K ka) nn + 6 - cs)%N.
Lemma gapEnd_nat ka nn cs :
  (3 * rk (P0K ka) (dK ka) (G0K ka) nn + nk (P0K ka) (dK ka) (G0K ka) nn + 6 - N.to_nat cs)%nat = N.to_nat (gapEnd ka nn cs).
Proof. unfold gapEnd, rkN, nkN, rk, nk. lia. Qed.
Lemma small_le4 (a b : nat) : (N.to_nat 4 <= 3 * a + b + 6)%nat.
Proof. lia. Qed.
End lin3e77_real.

Module lin3e95_odd.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_ddj lin3e23_seq lin3e65_const lin3e65_tp lin3e65_lock lin3e69_seq lin3e56_memo
 lin3e63_step lin3e74_ctr lin3e72_word lin3e72_climb lin3e69_stop lin3e76_odd lin3e29_chain lin3e71_step lin3e15_cross lin3e9_unit lin3e77_real
 lin3e95_spec.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
  assert (HY0 : (0 <= Yv)%Z) by (pose proof (Z.pow_nonneg 4 (Z.of_nat (2 * p + 5)) ltac:(clear;lia)); (clear - A1 EPP HY3 Hm P1 Y15 Yv;lia)).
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
  destruct (lin3e19_can.lowW_hi (2 * p + 4 - (2 * r + 5)) (2 * r + 5) (Z.to_N Yv)) as [M EM].
  replace (2 * p + 4 - (2 * r + 5) + (2 * r + 5))%nat with (2 * p + 4)%nat in EM by (clear - A1 A5 Am EPP ER Em HY1 HY3 Hm P1 Pa Y15 Yv r; lia).
  assert (Elow : lowW (Z.to_N Yv) (2 * r + 5) = oW r).
  { rewrite (lin3r20_jumpc.lowW_mod (Z.to_N Yv) (2 * r + 5)), HC. exact (lowW_eq (2 * r + 5) [] (oW r) NW (oW_len r)). }
  rewrite Elow in EM.
  exists r, M. split; [exact Em|].
  assert (NM : NF M).
  { pose proof (lin3r20_jumpc.NF_lowW (Z.to_N Yv) (2 * p + 4)) as H. rewrite EM in H. apply NF_app in H. tauto. }
  split; [exact NM|]. split; [|split].
  - pose proof (lowW_length (Z.to_N Yv) (2 * p + 4)) as H. rewrite EM, length_app, oW_len in H. exact H.
  - unfold wJs. fold Yv. replace (2 * p + 5)%nat with (S (2 * p + 4)) by (clear;lia). rewrite lowW_S, EM. f_equal.
    replace (S (2 * p + 4)) with (2 * p + 5)%nat by (clear;lia).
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
  destruct (kOf_par m0 l Hm HN HL) as [KP _]. specialize (KP Ho).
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
    replace (2 * p + 6)%nat with (S (2 * p + 5)) by (clear;lia). lia.
  - cbn [phi_ plo N.of_nat] in X7. change (N.pos (Pos.of_succ_nat 0)) with 1%N in X7. clear - Em Hm KP Pa X7;lia.
Qed.
End OddSpec.
End lin3e95_odd.

Module lin3e95_even.
Import Lia Individual62 ES_v3 lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_ddj lin3e23_seq lin3e65_const lin3e69_lci lin3e55_off
 List Arith NArith ZArith Bool lin3e56_memo lin3e63_step lin3e70_chk lin3e55_chk lin3e72_word lin3e72_climb lin3e69_stop lin3e76_num lin3e76_stop
 lin3e71_step lin3e15_cross lin3e9_unit lin3e77_real lin3e95_spec lin3e95_odd ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma shp_rpCD_B n : shp 1 (rp pC pD n ++ [pB]) = rp pA pC n ++ [pB] /\ lastlo 1 (rp pC pD n ++ [pB]) = 1.
Proof. induction n as [|n [IH1 IH2]]; [split; reflexivity|]. cbn [rp app shp lastlo plo phi_ lin3e17_ddj.mkp]. rewrite IH1, IH2. split; reflexivity. Qed.
#[local] Set Default Proof Using "All".
Section EvenSpec.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation a := (aL m0).
Local Notation u := (4 ^ Z.of_nat (lp l - 1))%Z.
Local Notation Fk := (16 ^ Z.of_nat (kOf l - 1))%Z.
Local Notation G1 Fb := (G1F (lp l) (ost2 (oE l Fb))).
Local Notation F2 Fb := (Fb2F (lp l) (ost3 (oE l Fb))).
Local Notation Y Fb := (YF (S (S (lp l))) (lp l) (G1F (lp l) (ost2 (oE l Fb))) (Fb2F (lp l) (ost3 (oE l Fb)))).
Theorem Yeven_val Fb : FbReal m0 l Fb ->
  (15 * Y Fb = 61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u - 1069056 * Fk - 6720 * a - 2184)%Z.
Proof.
  intro HF. destruct (even_out_val m0 l Hm He HR Fb HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EY & E1 & E2 & Ez & EL & _).
  rewrite EY.
  set (uu := (u * u)%Z) in *. set (uf := (u * Fk)%Z) in *. set (ua := (u * a)%Z) in *. set (u1 := u) in *. set (ff := Fk) in *.
  set (e1 := EvEF (S (S p)) (p - 1) (G1E p c k gA gB)) in *. set (e2 := EvEF (S (S p)) p (G2E p c k gA gB)) in *.
  set (zz := zA p c gA gB k) in *. set (lm := LN_ (p - 1)) in *. clearbody uu uf ua u1 ff e1 e2 zz lm. lia.
Qed.
Theorem wJ_even Fb : FbReal m0 l Fb -> exists r M, m0 = 2 * r /\ NF M /\ length M + (2 * r + 6) = 2 * p + 4 /\
  wJF (S (S p)) p (G1 Fb) (F2 Fb) = pD :: M ++ yW r /\ Z.of_N (Tv (wJF (S (S p)) p (G1 Fb) (F2 Fb))) = Y Fb.
Proof.
  intro HF. pose proof HR as (_ & HN & HL & _). pose proof (Yeven_val Fb HF) as Y15.
  destruct (ev_rt m0 l Hm He HN HL) as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (factsR m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & A3 & V1 & _). destruct (bnds m0 l Hm He HN HL) as (B1 & B2 & B3 & B4 & B5 & B6 & _ & B8 & B9).
  destruct (win_size m0 l Hm He HN HL) as [WS WP]. destruct (atoms m0 l Hm He HN HL) as (_ & _ & _ & _ & _ & _ & A7 & A8 & _).
  destruct (yV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  set (Yv := Y Fb) in *.
  assert (HY0 : (0 <= Yv)%Z).
  { set (uu := (u * u)%Z) in *. set (uf := (u * Fk)%Z) in *. set (ua := (u * a)%Z) in *. set (u1 := u) in *. set (ff := Fk) in *. set (aa := a) in *. clearbody uu uf ua u1 ff aa Yv. clear - Y15 B1 B2 B3 B4 B5 B6 B8 B9 A7 A8. lia. }
  assert (EPP : (4 ^ Z.of_nat (2 * p + 5) = 16384 * (u * u))%Z).
  { replace (Z.of_nat (2 * p + 5)) with (Z.of_nat (p - 1) + Z.of_nat (p - 1) + 7)%Z by (clear - WP; lia). rewrite !Z.pow_add_r by (clear; lia). change (4 ^ 7)%Z with 16384%Z. ring. }
  assert (HY1 : (Yv < 4 ^ Z.of_nat (2 * p + 5))%Z).
  { rewrite EPP. set (uu := (u * u)%Z) in *. set (uf := (u * Fk)%Z) in *. set (ua := (u * a)%Z) in *. set (u1 := u) in *. set (ff := Fk) in *. set (aa := a) in *. clearbody uu uf ua u1 ff aa Yv. clear - Y15 B1 B2 B3 B4 B5 B6 B8 B9 A7 A8. lia. }
  assert (HC : (Z.to_N Yv mod 4 ^ N.of_nat (S (2 * r + 6)))%N = Tv (yW r)).
  { apply cong_mod; [exact HY0 | apply yW_len |].
    pose proof (yW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : (4 ^ Z.of_nat (S (2 * r + 6)) = 16384 * 16 ^ Z.of_nat r)%Z).
    { replace (Z.of_nat (S (2 * r + 6))) with (2 * Z.of_nat r + 7)%Z by (clear; lia). rewrite Z.pow_add_r, Z.pow_mul_r by (clear; lia). change (4 ^ 2)%Z with 16%Z. change (4 ^ 7)%Z with 16384%Z. ring. }
    replace (15 * (Yv - Z.of_N (Tv (yW r))))%Z with
      (u * (61440 * u - 171048960 * Fk - 1382400 * a - 448800) + (- 1069056) * Fk + (-6) * 4 ^ Z.of_nat (S (2 * r + 6)))%Z.
    2: { rewrite EP. replace (u * (61440 * u - 171048960 * Fk - 1382400 * a - 448800))%Z
           with (61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u)%Z by ring.
         set (X := (16 ^ Z.of_nat r)%Z) in *. set (TV := Z.of_N (Tv (yW r))) in *.
         set (uu := (u * u)%Z) in *. set (uf := (u * Fk)%Z) in *. set (ua := (u * a)%Z) in *. set (u1 := u) in *. set (ff := Fk) in *. set (aa := a) in *.
         clearbody X TV uu uf ua u1 ff aa Yv. clear - Y15 HT A4. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|].
    - apply Z.divide_mul_l. apply p4_dvd. clear - Em Hr Ek Ht Kp WP. lia.
    - apply Z.divide_mul_r. rewrite p16_4. apply p4_dvd. clear - Em Hr Ek Ht Kp WP. lia.
    - apply Z.divide_mul_r. apply Z.divide_refl. }
  assert (NW : NF (yW r)) by (rewrite EW; apply NF_app; split; [repeat constructor | exact NV]).
  assert (Hsz : (2 * r + 6 <= 2 * p + 4)%nat) by (clear - Em Hr Ek Ht Kp WP; lia).
  destruct (lin3e19_can.lowW_hi (2 * p + 4 - (2 * r + 6)) (2 * r + 6) (Z.to_N Yv)) as [M EM].
  replace (2 * p + 4 - (2 * r + 6) + (2 * r + 6))%nat with (2 * p + 4)%nat in EM by (clear - Hsz; lia).
  assert (Elow : lowW (Z.to_N Yv) (2 * r + 6) = yW r).
  { rewrite (lin3r20_jumpc.lowW_mod (Z.to_N Yv) (2 * r + 6)), HC. exact (lowW_eq (2 * r + 6) [] (yW r) NW (yW_len r)). }
  rewrite Elow in EM.
  exists r, M. split; [exact Em|].
  assert (NM : NF M).
  { pose proof (lin3r20_jumpc.NF_lowW (Z.to_N Yv) (2 * p + 4)) as H. rewrite EM in H. apply NF_app in H. tauto. }
  split; [exact NM|]. split; [|split].
  - pose proof (lowW_length (Z.to_N Yv) (2 * p + 4)) as H. rewrite EM, length_app, yW_len in H. exact H.
  - unfold wJF. fold Yv. replace (S (S p) + p + 3)%nat with (S (2 * p + 4)) by (clear; lia). rewrite lowW_S, EM. f_equal.
    replace (S (2 * p + 4)) with (2 * p + 5)%nat by (clear; lia).
    rewrite div0; [reflexivity|].
    apply N2Z.inj_lt. rewrite p4_NZ, Z2N.id by exact HY0. exact HY1.
  - unfold wJF. fold Yv. replace (S (S p) + p + 3)%nat with (2 * p + 5)%nat by (clear; lia).
    pose proof (lin3r20_jumpc.Tv_lowW (Z.to_N Yv) (2 * p + 5)) as H.
    assert (Hx4 : (Z.to_N Yv mod 4)%N = 0%N).
    { pose proof (mod_pow_le (Z.to_N Yv) 1 (S (2 * r + 6)) ltac:(clear; lia)) as H4. rewrite HC in H4. change (4 ^ N.of_nat 1)%N with 4%N in H4.
      rewrite <- H4. apply Tv_mod4. }
    rewrite Hx4, N.add_0_r in H. rewrite H, N.mod_small; [apply Z2N.id; exact HY0|].
    apply N2Z.inj_lt. rewrite p4_NZ, Z2N.id by exact HY0. rewrite Nat2Z.inj_succ, Z.pow_succ_r by (clear; lia).
    pose proof (Z.pow_nonneg 4 (Z.of_nat (2 * p + 5)) ltac:(clear; lia)) as Hnn. clear - HY1 Hnn. lia.
Qed.
Definition ZfE (Fb : N) : list ps := shp 1 (tl (wJF (S (S p)) p (G1 Fb) (F2 Fb))) ++ [pB].
Theorem spec_even Fb : FbReal m0 l Fb ->
  specE l Fb = Some ((FO (S (S p) + p + 3) tE, stOf (S (S p) + p + 3) true (idx (ZfE Fb)),
                      Z.to_N (cntF (S (S p)) p (G1 Fb) (F2 Fb)) + 3), 4)%N /\
  okG (ZfE Fb) /\ (1 <= idx (ZfE Fb))%N /\ length (ZfE Fb) = 2 * p + 5 /\ NF (ZfE Fb) /\
  (Ev (ZfE Fb) = 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y Fb)%Z /\
  lin3s7_blk.cellsW (ZfE Fb) = (lin3s7_blk.cellsW (wJF (S (S p)) p (G1 Fb) (F2 Fb)) + 1)%N.
Proof.
  intro HF. pose proof HR as (_ & HN & HL & _).
  destruct (wJ_even Fb HF) as (r & M & Em & NM & LM & EJ & ETv).
  destruct (win_size m0 l Hm He HN HL) as [WS WP].
  destruct (yV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & _).
  assert (NW : NF (yW r)) by (rewrite EW; apply NF_app; split; [repeat constructor | exact NV]).
  set (d := lastlo 1 M).
  destruct (shp_rpCD_B r) as [S1 S2].
  assert (Esh : shp 1 (M ++ yW r) = (shp 1 M ++ [lin3e17_ddj.mkp d 0]) ++ ([pC; pD; pC; pC] ++ rp pA pC r ++ [pB])).
  { rewrite lin3e22_aend.shp_app. fold d. unfold yW. cbn [app shp plo phi_ rp]. rewrite S1.
    rewrite <- !app_assoc. cbn [app]. reflexivity. }
  assert (Ela : lastlo 1 (M ++ yW r) = 1).
  { rewrite lin3e22_aend.lastlo_app. fold d. unfold yW. cbn [app lastlo plo rp]. exact S2. }
  destruct (okGS_rpAC r [pB; pB] 21%N 4%N eq_refl) as (s1 & E1).
  set (L := LpN (2 * r + length [pB; pB])) in *. pose proof (LpN_pos (2 * r + length [pB; pB])) as HLp. fold L in HLp.
  set (L1 := (4 * L + 1)%N). set (L2 := (4 * L1 + 1)%N). set (L3 := (4 * L2 + 1)%N).
  assert (EV : okGS (([pC; pD; pC; pC] ++ rp pA pC r ++ [pB]) ++ [pB]) = Some (4 * L3 + 1, s1 + 2 * L + 2 * L1 + 3 * L2 + 2 * L3)%N).
  { rewrite <- !app_assoc. cbn [app okGS]. rewrite E1. reflexivity. }
  assert (HU : (N.of_nat (length (shp 1 M ++ [lin3e17_ddj.mkp d 0])) <= s1 + 2 * L + 2 * L1 + 3 * L2 + 2 * L3)%N).
  { rewrite length_app, shp_length. cbn [length].
    pose proof (LpN_ge4 (2 * r + length [pB; pB])) as G4. fold L in G4. cbn [length] in G4.
    replace (2 * r + 2)%nat with (m0 + 2)%nat in G4 by (clear - Em; lia).
    replace (m0 + 5)%nat with (S (S (S (m0 + 2)))) in WS by (clear; lia). rewrite !Nat2N.inj_succ, !N.pow_succ_r' in WS.
    unfold L3, L2, L1. clear - G4 WS LM. lia. }
  assert (NJ : NF (pD :: M ++ yW r)) by (constructor; [reflexivity | apply NF_app; split; assumption]).
  assert (LJ : S (length (M ++ yW r)) = S (S p) + p + 3) by (rewrite length_app, yW_len; clear - LM; lia).
  destruct (spec_gen (S (S p) + p + 3) pD (M ++ yW r) (Z.to_N (cntF (S (S p)) p (G1 Fb) (F2 Fb))) _ _ _ _ NJ LJ Ela Esh EV HU)
    as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  change (plo pD) with 1 in X1, X2, X3, X4, X5, X6, X7. unfold ZfE. rewrite EJ. cbn [tl].
  split; [unfold specE; rewrite EJ; exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [rewrite X4; clear; lia|]. split; [exact X5|]. split.
  - change (Z.of_nat (phi_ pD)) with 0%Z in X6. rewrite <- EJ, ETv in X6.
    replace (2 * p + 6)%nat with (S (S (S p) + p + 3)) by (clear; lia). clear - X6. lia.
  - change (N.of_nat (phi_ pD)) with 0%N in X7. clear - X7. lia.
Qed.
End EvenSpec.
End lin3e95_even.

Module lin3e95_end.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3e21_chk lin3e15_psi lin3e23_seq lin3e65_lock lin3e35_kap lin3e55_off lin3e56_memo
 lin3e63_step lin3e72_ind lin3e72_join lin3e55_chk lin3e76_num lin3e76_stop lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain
 lin3e16_res lin3e21_res lin3e71_step lin3e9_unit lin3e50_sweep lin3e51_wakef lin3e77_real lin3e95_odd lin3e95_even.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem last_chunk_nums ka nn : 3 <= ka -> fitsK ka nn ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in
  (3 * Z.of_nat (rk P d G0 nn) = 2 * Z.of_N (GK ka (i0K ka + nn)) + kcK ka + 2 * Z.of_nat P + 2 /\
   2 * Z.of_nat (nk P d G0 nn) = 3 * Z.of_nat (rk P d G0 nn) - kpZ P (kcK ka))%Z.
Proof.
  intros Hk Hfit P d G0. pose proof Hfit as [H1 _].
  pose proof (resB_ok ka nn Hk Hfit) as HB. fold P d G0 in HB.
  destruct (resB_parts _ _ _ _ _ _ _ _ HB) as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & _).
  destruct (resB_e19 _ _ _ _ _ _ _ _ HB (nn - 1) (le_n _)) as (_ & C2 & _).
  replace (S (nn - 1)) with nn in C2 by (clear - G0 HP Hdiv Hk Hm P d;lia).
  pose proof (res_rho P _ d G0 nn (kcK ka) HP HC HG0 Hdiv Hmax Hlt Hwin nn (le_n _) (regB_Reg _ _ _ _ _ _ _ _ HB nn ltac:(clear - G0 HP Hdiv Hk P d;lia))) as R2.
  pose proof (V0_K ka Hk) as EV. fold P in EV. rewrite EV in R2.
  assert (Eg : gk d G0 nn = GK ka (i0K ka + nn)) by (unfold d, G0, G0K; apply (gk_GK ka Hk)).
  rewrite Eg in R2. destruct C2 as (_ & _ & En2 & _).
  split; [(clear - G0 HG0 HP Hdiv Hk P R2 d;lia) | exact En2].
Qed.
Theorem gapEnd_closed ka nn cs : 3 <= ka -> fitsK ka nn -> (cs <= 6)%N ->
  (gapEnd ka nn cs + cs = 3 * GK ka (i0K ka + nn) + 9 * N.of_nat (P0K ka) + 29)%N.
Proof.
  intros Hk Hfit Hcs. destruct (last_chunk_nums ka nn Hk Hfit) as [E1 E2]. unfold kpZ in E2.
  pose proof (gapEnd_nat ka nn cs) as EN.
  set (r := rk _ _ _ _) in *. set (n := nk _ _ _ _) in *. set (G := GK _ _) in *. set (g := gapEnd _ _ _) in *. set (kc := kcK ka) in *.
  clearbody r n G g kc. lia.
Qed.
Theorem end_odd_law m0 l Fb0 Ktop W0 r0 g Z : 1 <= m0 -> Nat.odd m0 = true -> RealL m0 l ->
  let P0 := P0K (m0 + 2) in let nn := kOf l - i0K (m0 + 2) - 1 in
  let rhoa := rk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in let na := nk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Wa := Wk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LOd m0 l Fb0) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden (FO (2 * lp l + 5) tE, stOf (2 * lp l + 5) false (idx (ZfO m0 l Fb0)),
        Z.to_N (cntZ (lp l) (KfL (lp l)) (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)))
                     (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l))) + 3)%N
       (LbotO l) ([S0]^^(N.to_nat (gapEnd (m0 + 2) nn 4)) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros Hm Ho HR P0 nn rhoa na Wa HK HW HZ.
  destruct (spec_odd m0 l Hm Ho HR Fb0) as (ES & _).
  pose proof (end_odd m0 l Hm Ho HR Fb0 _ _ Ktop W0 r0 g Z ES HK HW (small_le4 _ _) HZ) as X.
  rewrite <- (gapEnd_nat (m0 + 2) nn 4). exact X.
Qed.
Theorem end_even_law m0 l Fb Ktop W0 r0 g Z : 2 <= m0 -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb ->
  let P0 := P0K (m0 + 2) in let nn := kOf l - i0K (m0 + 2) in
  let rhoa := rk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in let na := nk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Wa := Wk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden (FO (S (S (lp l)) + lp l + 3) tE, stOf (S (S (lp l)) + lp l + 3) true (idx (ZfE l Fb)),
        Z.to_N (cntF (S (S (lp l))) (lp l) (G1F (lp l) (ost2 (oE l Fb))) (Fb2F (lp l) (ost3 (oE l Fb)))) + 3)%N
       (LbotE l Fb) ([S0]^^(N.to_nat (gapEnd (m0 + 2) nn 4)) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros Hm He HR HF P0 nn rhoa na Wa HK HW HZ.
  destruct (spec_even m0 l Hm He HR Fb HF) as (ES & _).
  pose proof (end_even m0 l Hm He HR Fb _ _ Ktop W0 r0 g Z ES HK HW (small_le4 _ _) HZ) as X.
  rewrite <- (gapEnd_nat (m0 + 2) nn 4). exact X.
Qed.
Theorem gap_odd m0 l : 1 <= m0 -> Nat.odd m0 = true -> RealL m0 l ->
  (gapEnd (m0 + 2) (kOf l - i0K (m0 + 2) - 1) 4 = 3 * GK (m0 + 2) (kOf l - 1) + 18 * N.of_nat (lp l) + 52)%N.
Proof.
  intros Hm Ho HR. pose proof HR as (_ & HN & HL & _). destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _ & EK).
  pose proof (gapEnd_closed (m0 + 2) _ 4%N ltac:(lia) FT ltac:(lia)) as E.
  rewrite (P0K_real m0 l Hm HN HL) in E.
  replace (i0K (m0 + 2) + (kOf l - i0K (m0 + 2) - 1)) with (kOf l - 1) in E by lia. lia.
Qed.
Theorem gap_even m0 l : 2 <= m0 -> Nat.even m0 = true -> RealL m0 l ->
  (gapEnd (m0 + 2) (kOf l - i0K (m0 + 2)) 4 = 3 * GK (m0 + 2) (kOf l) + 18 * N.of_nat (lp l) + 52)%N.
Proof.
  intros Hm He HR. pose proof HR as (_ & HN & HL & _). destruct (fits_even m0 l Hm He HN HL) as (FT & _ & EK & _).
  pose proof (gapEnd_closed (m0 + 2) _ 4%N ltac:(lia) FT ltac:(lia)) as E.
  rewrite (P0K_real m0 l ltac:(lia) HN HL) in E. rewrite EK in E. lia.
Qed.
Definition spec_seq_odd n (He : Nat.even n = true) :=
  spec_odd (S n) (seqL n) (le_n_S 0 n (Nat.le_0_l n)) (eq_trans (Nat.odd_succ n) He) (memo_seq_closed n).
Definition spec_seq_even n (Ho : Nat.odd n = true) :=
  spec_even (S n) (seqL n) (proj1 (n_ev n Ho)) (proj2 (n_ev n Ho)) (memo_seq_closed n).
End lin3e95_end.

Module lin3e109_cst.
Import lin3t_round lin3b1_jump lin3e16_child lin3e21_chk lin3r13_psi lin3e35_kap lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e83_law
 lin3e35_cst Znumtheory Zpow_facts lin3e95_end.
Local Open Scope Z_scope.
Section C.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0 := (P0K ka).
Notation rho := (rk P0 (dK ka) (G0K ka) nn).
Lemma cells_last : Z.of_nat (cellsF (FE (S P0) tE) rho) = kcK ka.
Proof.
  pose proof Hfit as [H1 _].
  destruct (lin3e21_chk.resB_e19 P0 (ka + 3) (ka + 3) (dK ka) (G0K ka) nn (nn - 1) (kcK ka) (resB_ok ka nn Hk Hfit) (nn - 1) (le_n _))
    as (_ & Ch & _).
  replace (S (nn - 1)) with nn in Ch by lia. destruct Ch as (_ & _ & _ & Ec).
  rewrite <- Ec. unfold lin3e16_child.cE. rewrite <- cellsFN_eq. unfold cellsFN. cbn [phiFN fst snd tlen tc length].
  rewrite Nat.add_0_r. reflexivity.
Qed.
Lemma cells_zero : Z.of_nat (cellsF (FE (S P0) tE) 0) = 7 * Z.of_nat P0 + 19.
Proof.
  pose proof (psiE_K ka Hk) as E. unfold lin3r13_psi.psi in E. change 0%N with (N.of_nat 0) in E. rewrite cellsFN_eq in E. lia.
Qed.
Lemma kc_le : kcK ka <= 7 * Z.of_nat P0 + 15.
Proof. unfold kcK. destruct (Nat.odd ka); lia. Qed.
Theorem used_last :
  Z.of_nat (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0)) = 3 * Z.of_nat rho + 7 * Z.of_nat P0 + 19 - kcK ka.
Proof.
  rewrite (cOv_K ka Hk), Nat.add_0_r. unfold usedF. rewrite Nat.sub_diag.
  pose proof cells_last. pose proof cells_zero. pose proof kc_le. lia.
Qed.
Theorem used_last_GK :
  Z.of_nat (4 + (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0))) = 2 * Z.of_N (GK ka (i0K ka + nn)) + 9 * Z.of_nat P0 + 25.
Proof.
  pose proof used_last as U. destruct (last_chunk_nums ka nn Hk Hfit) as [E _]. cbv zeta in E. lia.
Qed.
End C.
Definition gOf (ka nn : nat) : Z := tok1 ka (i0K ka + (nn - 2)) - 2 * Z.of_N (GK ka (i0K ka + nn)) - 9 * Z.of_nat (P0K ka) - 27.
Definition hOf (ka nn : nat) : Z := tokJ ka (i0K ka + (nn - 2)) 2 - 2.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3r13_psi.psi lin3m2_ahalf.cOv lin3e35_kap.P0K.
Lemma room_gOf ka nn : (3 <= ka)%nat -> fitsK ka nn -> 0 <= gOf ka nn ->
  tok1 ka (i0K ka + (nn - 2)) - 2 =
  Z.of_nat (4 + (usedF (FE (S (P0K ka)) tE) (rk (P0K ka) (dK ka) (G0K ka) nn) (rk (P0K ka) (dK ka) (G0K ka) nn) + lin3m2_ahalf.cOv (S (P0K ka)) + Z.to_nat (gOf ka nn))).
Proof.
  intros Hk Hfit Hg. pose proof (used_last_GK ka nn Hk Hfit) as U. unfold gOf in *. lia.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3r13_psi.psi lin3m2_ahalf.cOv lin3e35_kap.P0K.
End lin3e109_cst.

Module lin3e98_inst.
Import lin3e65_const lin3e65_lock lin3e55_off lin3e23_seq lin3e56_memo lin3e63_step lin3e55_chk lin3e76_num lin3e76_stop lin3e36_res lin3e29_chain
 lin3e71_step lin3e54_e3end lin3e95_even lin3e95_wake lin3e51_vseg lin3e51_wakef.
Local Open Scope Z_scope.
Definition VO (m0 : nat) (l : Lv) (Fb0 : N) : Z :=
  16 * absIseg 0 (2 * lp l + 3) (Iw (lp l) (YsZ (lp l) (KfL (lp l)) (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)))
     (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l))) (GK (m0 + 2) (kOf l - 1))) + 16.
Definition VE (m0 : nat) (l : Lv) (Fb : N) : Z :=
  16 * absIseg 0 (2 * lp l + 3) (Iw (lp l) (YF (S (S (lp l))) (lp l) (G1F (lp l) (ost2 (oE l Fb))) (Fb2F (lp l) (ost3 (oE l Fb))))
     (GK (m0 + 2) (kOf l))) + 16.
Definition VEn (m0 p k : nat) : Z :=
  16 * absIseg 0 (2 * p + 3) (4 * ((61440 * (4 ^ Z.of_nat (p - 1) * 4 ^ Z.of_nat (p - 1)) - 171048960 * (4 ^ Z.of_nat (p - 1) * 16 ^ Z.of_nat (k - 1)) -
     1382400 * (4 ^ Z.of_nat (p - 1) * aL m0) - 448800 * 4 ^ Z.of_nat (p - 1) - 1069056 * 16 ^ Z.of_nat (k - 1) - 6720 * aL m0 - 2184) / 15) +
     6 * Z.of_N (GK (m0 + 2) k) + 36 * Z.of_nat p + 118 - 2 * 4 ^ Z.of_nat (2 * p + 4)) + 16.
Theorem VE_num m0 l Fb : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb -> VE m0 l Fb = VEn m0 (lp l) (kOf l).
Proof.
  intros Hm He HR HF. unfold VE, VEn, Iw. pose proof (Yeven_val m0 l Hm He HR Fb HF) as Y15.
  set (Y := YF _ _ _ _) in *. rewrite <- Y15, (Z.mul_comm 15 Y), Z.div_mul by lia. reflexivity.
Qed.
Definition I4 : Z := VEn 2 978 486 - Z.of_N (z3_g2 - bneed 1959).
End lin3e98_inst.
