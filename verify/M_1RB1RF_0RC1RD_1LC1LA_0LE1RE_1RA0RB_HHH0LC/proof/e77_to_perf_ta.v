(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb d0_to_e12_ret d26_to_e65_const d27_to_e65_tail
 d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval e17_to_e19_step e17_to_f74_low e19_to_e21_chk e22_aend_to_aend e22_to_e55_even e25_to_e74_c0
 e26_to_e485_digits e27_to_e28_merge e29_to_e55_aoff e29_to_e67_alg e36_to_e78_old e48_to_e88_norm e49_to_e95_spec e50_to_e87_run e51_to_e111_item
 e51_to_e98_case e54_to_e121_law e55_to_e63_step e56_to_e57_ev e67_to_e72_word e68_to_e71_cert e72_climb_to_climb e72_to_e74_stk e72_to_e76_stop
 e98_to_e240_wake m1_to_m2_reent.
From L3 Require lin3e106_width lin3e76_res.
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
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e9_inv.mZ.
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
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e9_inv.mZ.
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
  assert (Hsz : (2 * r + 5 <= 2 * p + 4)%nat) by (clear - Em KP K2; lia).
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

Module lin3e95_wake.
Local Open Scope Z_scope. Local Open Scope N_scope. Local Open Scope nat_scope.
Definition Iw (p : nat) (Y : Z) (GKl : N) : Z := (4 * Y + 6 * Z.of_N GKl + 36 * Z.of_nat p + 118 - 2 * 4 ^ Z.of_nat (2 * p + 4))%Z.
End lin3e95_wake.

Module lin3e98_real.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d16_epk lin3s7_blk lin3e15_psi lin3e23_seq lin3e65_const lin3e65_lock
 lin3e69_easy lin3e69_seq lin3e35_kap lin3e55_off lin3e56_memo lin3e63_step lin3e67_step lin3e67_lock lin3e74_cyc lin3e55_chk lin3e69_stop lin3e76_num
 lin3e76_stop lin3e76_gap lin3e76_odd lin3e36_res lin3e29_chain lin3e71_step lin3e9_unit lin3e50_sweep lin3e77_real lin3e95_odd lin3e95_even
 lin3e95_end lin3e95_wake lin3e50_vmap lin3e51_vseg lin3e51_wakef lin3r20_round lin3e9_inv lin3e17_any lin3e98_frz0 lin3e98_wake.
Local Open Scope Z_scope.
Lemma fz_cells p : (2 <= Lp p)%nat -> N.of_nat (lin3b1_jump.rl (Tp :: T1 :: fzr p)) = (11 + 6 * N.of_nat p + kapG 2 p)%N.
Proof.
  intro H2. rewrite fzr_eq.
  pose proof (cells_fam (FO p t1) (2 * LpN p - 1)%N (or_intror eq_refl)) as CF. rewrite cellsO in CF.
  cbn [maxSN baseF hdF rrF levF isOdd tlen] in CF. pose proof (LpN_eq p) as EL.
  specialize (CF ltac:(lia)).
  assert (X1 : ((2 * LpN p - 1 =? 0) = false)%N) by (apply N.eqb_neq; lia).
  assert (X2 : ((2 * LpN p - 1 <=? LpN p) = false)%N) by (apply N.leb_gt; lia).
  rewrite X1, X2 in CF.
  replace (N.to_nat (2 * LpN p - 1)) with (2 * Lp p - 1)%nat in CF by lia.
  unfold kapG, gB in *. replace (LpN p - 2)%N with (2 * LpN p - 1 - LpN p - 1)%N by lia. change (tlen t1) with 1%nat in CF. lia.
Qed.
Theorem Nfz_real ka : (3 <= ka)%nat -> N.of_nat (Nfz (P0K ka)) = bneed (P0K ka).
Proof.
  intro Hk. set (P0 := P0K ka).
  assert (EP : N.of_nat P0 = (23 * LpN (ka - 1) + 4)%N) by (unfold P0, P0K, lK; lia).
  pose proof (lin3e35_kap.kapB_fam (ka - 1) 2 P0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as KB.
  rewrite (lin3e35_kap.tail1 (ka - 1) ltac:(lia)) in KB.
  pose proof (lin3d16_epk.Lp_ge4 (ka - 1)) as L4. pose proof (LpN_eq (ka - 1)) as EL1.
  assert (HP1 : (1 <= P0)%nat) by lia.
  assert (H2 : (2 <= Lp P0)%nat).
  { pose proof (LpN_16 P0 ltac:(lia)) as H16. pose proof (LpN_eq P0). lia. }
  pose proof (fz_cells P0 H2) as FC. pose proof (frz_room0 P0) as FR.
  unfold bneed. rewrite lin3e0_fastphi.LpF_eq. pose proof (LpN_eq P0) as EL.
  assert (KA : (N.of_nat (ka - 1) <= LpN (ka - 1))%N) by lia.
  lia.
Qed.
Lemma pol_le p : (3 <= p)%nat -> 64 * (Z.of_nat p * Z.of_nat p) + 500 * Z.of_nat p + 1000 <= 4 ^ Z.of_nat (2 * p).
Proof.
  induction p as [|p IH]; [lia|]. intro H3. destruct (Nat.eq_dec p 2) as [->|Hn]; [cbn; lia|].
  specialize (IH ltac:(lia)).
  replace (Z.of_nat (2 * S p)) with (Z.of_nat (2 * p) + 2) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 2) with 16.
  rewrite Nat2Z.inj_succ. set (x := Z.of_nat p) in *. set (xx := x * x) in *.
  replace (Z.succ x * Z.succ x) with (xx + 2 * x + 1) by (unfold xx; ring).
  assert (0 <= x) by (unfold x; lia). assert (0 <= xx) by (unfold xx; nia). lia.
Qed.
Lemma mf0_q p : mf0 (2 * p + 5) = (16 * (p * p) + 84 * p + 110)%nat.
Proof. unfold mf0. ring. Qed.
Lemma pw_split p : 4 ^ Z.of_nat (2 * p + 5) = 1024 * 4 ^ Z.of_nat (2 * p) /\ 4 ^ Z.of_nat (2 * p + 6) = 4096 * 4 ^ Z.of_nat (2 * p) /\
  4 ^ Z.of_nat (2 * p + 4) = 256 * 4 ^ Z.of_nat (2 * p) /\ 4 ^ Z.of_nat (2 * p + 3) = 64 * 4 ^ Z.of_nat (2 * p) /\
  4 ^ Z.of_nat (2 * p) = 4 ^ Z.of_nat p * 4 ^ Z.of_nat p.
Proof.
  repeat split.
  - replace (Z.of_nat (2 * p + 5)) with (Z.of_nat (2 * p) + 5) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 5) with 1024. ring.
  - replace (Z.of_nat (2 * p + 6)) with (Z.of_nat (2 * p) + 6) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 6) with 4096. ring.
  - replace (Z.of_nat (2 * p + 4)) with (Z.of_nat (2 * p) + 4) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 4) with 256. ring.
  - replace (Z.of_nat (2 * p + 3)) with (Z.of_nat (2 * p) + 3) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 3) with 64. ring.
  - replace (Z.of_nat (2 * p)) with (Z.of_nat p + Z.of_nat p) by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Theorem wake_sized p hb w n G g2 : (3 <= p)%nat -> okG w -> (1 <= idx w)%N -> length w = (2 * p + 5)%nat -> (G mod 4 = 0)%N ->
  let E := Ew w - Z.of_N G in let h := hdd hb in
  0 <= E -> 2 * E + 578 * 4 ^ Z.of_nat (2 * p) <= 8192 * (1 + Z.of_nat h) * 4 ^ Z.of_nat (2 * p) ->
  (N.of_nat (Nfz (2 * p + 3)) + 12 * N.of_nat (4 * p + 11) <= g2)%N ->
  exists Z n' ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (4 * p + 11)%nat /\
    Ew Z + Z.of_N ck = 16 * absIseg 0 (2 * p + 3) (Iwk h (2 * p + 5) (2 * p + 3) E) + 16 /\
    (ck <= 12 * N.of_nat (4 * p + 11))%N /\ (ck mod 4 = 0)%N /\
    vof (FE (4 * p + 11) t1, idx Z, n') =
      VS 0 false (4 * p + 11) 0 (16 * absIseg 0 (2 * p + 3) (Iwk h (2 * p + 5) (2 * p + 3) E) + 16 - Z.of_N ck) (n' + lin3s7_blk.cellsW Z) /\
    forall l rr, rden (FO (2 * p + 5) tE, stOf (2 * p + 5) hb (idx w), n) l ([S0]^^(N.to_nat G) *> fzB (2 * p + 3) ([S0]^^(N.to_nat g2) *> rr)) -[tm]->+
                 rden (FE (4 * p + 11) t1, idx Z, n') l ([S0]^^(N.to_nat (g2 - N.of_nat (Nfz (2 * p + 3)) - ck)) *> rr).
Proof.
  intros Hp Hok H1 HL HG E h HE HS Hg.
  pose proof (wake_rden (2 * p + 5) hb w n G (2 * p + 3) g2 Hok H1 HL ltac:(lia) HG) as WR. cbv zeta in WR. fold E h in WR.
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). pose proof (pol_le p Hp) as PL.
  set (Q := 4 ^ Z.of_nat (2 * p)) in *. set (x := Z.of_nat p) in *. set (xx := x * x) in *.
  assert (Hx : 3 <= x) by (unfold x; (clear - Hp; lia)). assert (Hh : 0 <= Z.of_nat h <= 1) by (unfold h; destruct hb; cbn; (clear; lia)).
  assert (HhQ : 0 <= Z.of_nat h * Q) by (apply Z.mul_nonneg_nonneg; (first [clear - Hh Hx Q Q6 h x; lia | clear - Hh h; lia | clear - Hx Q Q6 x; lia | lia])).
  assert (EM : Z.of_nat (mf0 (2 * p + 5)) = 16 * xx + 84 * x + 110).
  { rewrite mf0_q. unfold xx, x. (clear; lia). }
  replace (2 * p + 5 + (2 * p + 3) + 3)%nat with (4 * p + 11)%nat in WR by (clear; lia).
  assert (EA : wakeV h (2 * p + 5) (2 * p + 3) E = 16 * absIseg 0 (2 * p + 3) (Iwk h (2 * p + 5) (2 * p + 3) E) + 16).
  { unfold wakeV. rewrite absIseg_eq, dtsN_dseg. reflexivity. }
  rewrite EA in WR. apply WR; clear WR.
  - exact HE.
  - rewrite EM, Q5. replace (8 * (1024 * Q) * (Z.of_nat h + 1)) with (8192 * Q + 8192 * (Z.of_nat h * Q)) by ring.
    replace (8192 * (1 + Z.of_nat h) * Q) with (8192 * Q + 8192 * (Z.of_nat h * Q)) in HS by ring. (clear - E HS Hp Hx PL Q Q6 h x xx; lia).
  - apply Nat2Z.inj_le. rewrite (Nat2Z.inj_mul 6), six_Lp.
    replace (Z.of_nat (S (2 * p + 3))) with (Z.of_nat (2 * p + 4)) by (clear;lia). rewrite Q4.
    rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, Nat2Z.inj_add, EM. fold x. (clear - Hp Hx PL Q Q6 QQ x xx; lia).
  - unfold Iwk. replace (Z.of_nat (S (2 * p + 3))) with (Z.of_nat (2 * p + 4)) by (clear;lia). rewrite Q5, Q4, Q3.
    replace (8 * (1 + Z.of_nat h) * (1024 * Q)) with (8192 * Q + 8192 * (Z.of_nat h * Q)) by ring.
    replace (8192 * (1 + Z.of_nat h) * Q) with (8192 * Q + 8192 * (Z.of_nat h * Q)) in HS by ring. (clear - E EM HS Hp Hx PL Q Q6 h x xx; lia).
  - clear - Hg;lia.
Qed.
Lemma mod4_of (G : N) m : Z.of_N G = 4 * m -> (G mod 4 = 0)%N.
Proof. intro H. apply N2Z.inj. rewrite N2Z.inj_mod, H, Z.mul_comm, Z.mod_mul by lia. reflexivity. Qed.
Lemma GK_mod4 m0 l j : (1 <= m0)%nat -> NumL l -> LockedL m0 l -> exists m, Z.of_N (GK (m0 + 2) j) = 4 * m.
Proof.
  intros Hm HN HL. pose proof (GK_val m0 l Hm HN HL j) as E.
  set (X := 4 ^ Z.of_nat (lp l) * ((1440 * aL m0 + 828) * 16 ^ Z.of_nat j)) in *.
  replace ((1440 * aL m0 + 828) * 16 ^ Z.of_nat j) with (4 * ((360 * aL m0 + 207) * 16 ^ Z.of_nat j)) in E by ring.
  set (B := (360 * aL m0 + 207) * 16 ^ Z.of_nat j) in *.
  exists (40 * X + B - 40 * 4 ^ Z.of_nat (lp l) - 505 * aL m0 - 167 - Z.of_N (GK (m0 + 2) j)). lia.
Qed.
Lemma odd_num (P F a aF PF PaF PP Y GKz p : Z) :
  P = 768 * aF + 256 * F -> PP = 768 * PaF + 256 * PF -> 1 <= F -> 5 <= a -> 0 <= aF -> 0 <= PF -> 0 <= PaF -> 4096 * PF <= PP ->
  1000000 <= P -> 1000000 * P <= PP -> a <= P -> p = 46 * a + 12 ->
  15 * Y = 47040 * PP - 167040 * (16 * PF) + 390 * P - 1044 * (16 * F) + 1920 * a + 624 ->
  5 * GKz = 160 * (1440 * PaF + 828 * PF) + (1440 * aF + 828 * F) - 160 * P - 2020 * a - 668 ->
  0 <= 2 * (4096 * PP) - 8 - 2 * Y - (3 * GKz + 18 * p + 52) /\
  2 * (2 * (4096 * PP) - 8 - 2 * Y - (3 * GKz + 18 * p + 52)) + 578 * PP <= 16384 * PP.
Proof. intros. lia. Qed.
Lemma even_num (u Fk a aF uF ua uaF uu Y GKz p : Z) :
  u = 768 * aF + 256 * Fk -> uu = 768 * uaF + 256 * uF -> 16384 * uF <= uu -> 50000000 * ua <= uu -> 1000000000 * u <= uu ->
  0 <= uF -> 0 <= ua -> 1000000000 <= u -> 16384 * Fk <= u -> 50000000 * a <= u -> 65536 <= Fk -> 21 <= a -> 0 <= aF -> p = 46 * a + 12 ->
  15 * Y = 61440 * uu - 171048960 * uF - 1382400 * ua - 448800 * u - 1069056 * Fk - 6720 * a - 2184 ->
  5 * GKz = 160 * (92160 * uaF + 52992 * uF) + (23040 * aF + 13248 * Fk) - 160 * (4 * u) - 2020 * a - 668 ->
  0 <= 4096 * (16 * uu) - 8 - 2 * Y - (3 * GKz + 18 * p + 52) /\
  2 * (4096 * (16 * uu) - 8 - 2 * Y - (3 * GKz + 18 * p + 52)) + 578 * (16 * uu) <= 8192 * (16 * uu).
Proof. intros. lia. Qed.
Lemma Iwk_Iw h p Ev Y GKz Gz : Gz = 3 * GKz + 18 * Z.of_nat p + 52 ->
  Ev = (1 + Z.of_nat h) * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y ->
  Iwk h (2 * p + 5) (2 * p + 3) (Ev - Gz) = 4 * Y + 6 * GKz + 36 * Z.of_nat p + 118 - 2 * 4 ^ Z.of_nat (2 * p + 4).
Proof.
  intros EG EE. unfold Iwk. destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ).
  replace (Z.of_nat (S (2 * p + 3))) with (Z.of_nat (2 * p + 4)) by lia. rewrite EE, EG, Q5, Q6, Q4.
  set (Q := 4 ^ Z.of_nat (2 * p)). set (hh := Z.of_nat h).
  replace (8 * (1 + hh) * (1024 * Q)) with (8192 * Q + 8192 * (hh * Q)) by ring.
  replace ((1 + hh) * (4096 * Q)) with (4096 * Q + 4096 * (hh * Q)) by ring. lia.
Qed.
Theorem wake_odd_law m0 l Fb0 n g2 : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l ->
  let p := lp l in let P0 := P0K (m0 + 2) in let nn := (kOf l - i0K (m0 + 2) - 1)%nat in
  let Gs := Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)) in
  let Fbs := FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l) in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YsZ p (KfL p) Gs Fbs) (GK (m0 + 2) (kOf l - 1))) + 16 in
  (bneed P0 + 12 * N.of_nat (4 * p + 11) <= g2)%N ->
  exists Z n' ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (4 * p + 11)%nat /\ Ew Z + Z.of_N ck = V /\
    (ck <= 12 * N.of_nat (4 * p + 11))%N /\ (ck mod 4 = 0)%N /\
    vof (FE (4 * p + 11) t1, idx Z, n') = VS 0 false (4 * p + 11) 0 (V - Z.of_N ck) (n' + lin3s7_blk.cellsW Z) /\
    forall L rr, rden (FO (2 * p + 5) tE, stOf (2 * p + 5) false (idx (ZfO m0 l Fb0)), n) L
                      ([S0]^^(N.to_nat (gapEnd (m0 + 2) nn 4)) *> fzB P0 ([S0]^^(N.to_nat g2) *> rr)) -[tm]->+
                 rden (FE (4 * p + 11) t1, idx Z, n') L ([S0]^^(N.to_nat (g2 - bneed P0 - ck)) *> rr).
Proof.
  intros Hm Ho HR p P0 nn Gs Fbs V Hg. subst Gs Fbs. pose proof HR as (_ & HN & HL & _).
  destruct (spec_odd m0 l Hm Ho HR Fb0) as (_ & Hok & H1 & HLn & _ & HEv & _). fold p in HEv, HLn.
  pose proof (gap_odd m0 l Hm Ho HR) as EG. fold nn p in EG.
  pose proof (P0K_real m0 l Hm HN HL) as EP. fold P0 p in EP.
  pose proof (Nfz_real (m0 + 2) ltac:(lia)) as ENf. fold P0 in ENf. clearbody P0. subst P0.
  destruct (atomsO m0 l Hm Ho HN HL) as (A1 & A2 & A3 & A4 & A5 & A6).
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2. pose proof (lev_pa m0 l Hm HN HL) as Pa. fold p in Pa.
  pose proof (P4_big m0 l Hm HN HL) as PB.
  pose proof (Yodd_val m0 l Hm Ho HR Fb0) as Y15. fold p in Y15.
  pose proof (GK_val m0 l Hm HN HL (kOf l - 1)) as GV.
  destruct (GK_mod4 m0 l (kOf l - 1) Hm HN HL) as [mg EMg].
  assert (EK : 16 ^ Z.of_nat (kOf l) = 16 * 16 ^ Z.of_nat (kOf l - 1)).
  { replace (Z.of_nat (kOf l)) with (Z.of_nat (kOf l - 1) + 1) by (clear - A1 A3 A4 K2 PB Pa Y15 p; lia). rewrite Z.pow_add_r by (first [clear - A1 A3 A4 K2 PB Pa p; lia | clear; lia | lia]). change (16 ^ 1) with 16. ring. }
  rewrite EK in *. fold p in A1, A3, A5, PB, Y15, GV.
  set (Y := YsZ p (KfL p) _ _) in *. set (GKz := Z.of_N (GK (m0 + 2) (kOf l - 1))) in *.
  set (F := 16 ^ Z.of_nat (kOf l - 1)) in *. set (P := 4 ^ Z.of_nat p) in *. set (a := aL m0) in *.
  set (G := gapEnd (m0 + 2) nn 4) in *.
  assert (EGz : Z.of_N G = 3 * GKz + 18 * Z.of_nat p + 52) by (rewrite EG; unfold GKz; lia).
  assert (F1 : 1 <= F) by (unfold F; apply (Z.pow_le_mono_r 16 0); (first [clear - A1 A2 A4 A6 EK F K2 P PB Pa a p; lia | clear; lia | lia])).
  assert (PF0 : 0 <= P * F) by (apply Z.mul_nonneg_nonneg; (first [clear - F F1 P PB; lia | clear - P PB; lia | clear - F F1; lia | lia])).
  assert (aF0 : 0 <= a * F) by (apply Z.mul_nonneg_nonneg; (first [clear - A4 F F1 a; lia | clear - A4 a; lia | clear - F F1; lia | lia])).
  assert (PaF0 : 0 <= P * (a * F)) by (apply Z.mul_nonneg_nonneg; (clear - F P PB a aF0;lia)).
  assert (HP : P = 768 * (a * F) + 256 * F) by (clear - A1 A4 A6 EK F F1 K2 P PB Pa a p; lia).
  assert (HPP : P * P = 768 * (P * (a * F)) + 256 * (P * F)).
  { transitivity (P * (768 * (a * F) + 256 * F)); [f_equal; exact HP | ring]. }
  assert (HPF : 4096 * (P * F) <= P * P).
  { replace (4096 * (P * F)) with (P * (4096 * F)) by ring. apply Z.mul_le_mono_nonneg_l; (first [clear - A3 F P PB; lia | clear - P PB; lia | clear - A3 F P; lia | lia]). }
  assert (HPb : 1000000 * P <= P * P) by (apply Z.mul_le_mono_nonneg_r; (clear - P PB; lia)).
  destruct (odd_num P F a (a * F) (P * F) (P * (a * F)) (P * P) Y GKz (Z.of_nat p) HP HPP F1 A4 aF0 PF0 PaF0 HPF PB HPb A5 Pa
              ltac:((clear - A6 EK F HP HPF HPb K2 P PB Pa Y Y15 a p; lia)) ltac:((clear - A6 EK EMg F GKz GV HP HPF HPb K2 P PB Pa a p; lia))) as [N1 N2].
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). fold P in QQ.
  assert (EvZ : Ew (ZfO m0 l Fb0) = (1 + Z.of_nat (hdd false)) * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y).
  { rewrite <- Ew_Ev, HEv. change (Z.of_nat (hdd false)) with 1. (clear - Y p; lia). }
  pose proof (wake_sized p false (ZfO m0 l Fb0) n G g2 ltac:((clear - A6 EK F HP HPF HPb K2 P PB Pa a p; lia)) Hok H1 HLn (mod4_of G (3 * mg + 207 * a + 67) ltac:((clear - A6 EG EK EMg F G GKz HP HPF HPb K2 P PB Pa a p; lia)))) as WS.
  cbv zeta in WS. rewrite (Iwk_Iw (hdd false) p _ Y GKz _ EGz EvZ) in WS.
  change (Z.of_nat (hdd false)) with 1 in *. rewrite Q6, QQ in EvZ. rewrite QQ in WS.
  specialize (WS ltac:((clear - A4 A5 EG EMg EvZ F G GKz GV HP HPb K2 P PB PF0 Pa Y Y15 a p; lia)) ltac:((clear - A3 EG EMg EvZ F G GKz GV HP HPF HPb K2 P PB Pa Y Y15 a p; lia)) ltac:((clear - A6 EK ENf F HP HPF HPb Hg K2 P PB Pa a p; lia))).
  destruct WS as (Z & n' & ck & B1 & B2 & B3 & B4 & B5 & B6 & B7 & R).
  exists Z, n', ck. unfold V, Iw. fold Y GKz.
  split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|]. split; [exact B6|].
  split; [exact B7|]. rewrite <- ENf. exact R.
Qed.
Theorem wake_even_law m0 l Fb n g2 : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb ->
  let p := lp l in let P0 := P0K (m0 + 2) in let nn := (kOf l - i0K (m0 + 2))%nat in
  let G1 := G1F p (ost2 (oE l Fb)) in let F2 := Fb2F p (ost3 (oE l Fb)) in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YF (S (S p)) p G1 F2) (GK (m0 + 2) (kOf l))) + 16 in
  (bneed P0 + 12 * N.of_nat (4 * p + 11) <= g2)%N ->
  exists Z n' ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (4 * p + 11)%nat /\ Ew Z + Z.of_N ck = V /\
    (ck <= 12 * N.of_nat (4 * p + 11))%N /\ (ck mod 4 = 0)%N /\
    vof (FE (4 * p + 11) t1, idx Z, n') = VS 0 false (4 * p + 11) 0 (V - Z.of_N ck) (n' + lin3s7_blk.cellsW Z) /\
    forall L rr, rden (FO (2 * p + 5) tE, stOf (2 * p + 5) true (idx (ZfE l Fb)), n) L
                      ([S0]^^(N.to_nat (gapEnd (m0 + 2) nn 4)) *> fzB P0 ([S0]^^(N.to_nat g2) *> rr)) -[tm]->+
                 rden (FE (4 * p + 11) t1, idx Z, n') L ([S0]^^(N.to_nat (g2 - bneed P0 - ck)) *> rr).
Proof.
  intros Hm He HR HF p P0 nn G1 F2 V Hg. subst G1 F2. pose proof HR as (_ & HN & HL & _).
  assert (Hm1 : (1 <= m0)%nat) by lia.
  destruct (spec_even m0 l Hm He HR Fb HF) as (_ & Hok & H1 & HLn & _ & HEv & _). fold p in HEv, HLn.
  pose proof (gap_even m0 l Hm He HR) as EG. fold nn p in EG.
  pose proof (P0K_real m0 l Hm1 HN HL) as EP. fold P0 p in EP.
  pose proof (Nfz_real (m0 + 2) ltac:(lia)) as ENf. fold P0 in ENf. clearbody P0. subst P0.
  destruct (atoms m0 l Hm He HN HL) as (A1 & _ & _ & A4 & A5 & _ & A7 & A8 & A9 & _).
  destruct (bnds m0 l Hm He HN HL) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  pose proof (Yeven_val m0 l Hm He HR Fb HF) as Y15. fold p in Y15.
  pose proof (GK_val m0 l Hm1 HN HL (kOf l)) as GV.
  destruct (GK_mod4 m0 l (kOf l) Hm1 HN HL) as [mg EMg].
  fold p in A1, A5, A9, B1, B2, B3, B4, B5, B6, B7, B8, B9, GV. rewrite A1, A4 in GV.
  set (Y := YF (S (S p)) p _ _) in *. set (GKz := Z.of_N (GK (m0 + 2) (kOf l))) in *.
  set (Fk := 16 ^ Z.of_nat (kOf l - 1)) in *. set (u := 4 ^ Z.of_nat (p - 1)) in *. set (a := aL m0) in *.
  set (G := gapEnd (m0 + 2) nn 4) in *.
  assert (EGz : Z.of_N G = 3 * GKz + 18 * Z.of_nat p + 52) by (rewrite EG; unfold GKz; lia).
  assert (aF0 : 0 <= a * Fk) by (apply Z.mul_nonneg_nonneg; (first [clear - A7 A8 Fk a; lia | clear - A8 a; lia | clear - A7 Fk; lia | lia])).
  destruct (even_num u Fk a (a * Fk) (u * Fk) (u * a) (u * (a * Fk)) (u * u) Y GKz (Z.of_nat p) A5 ltac:((clear - A4 A5 A7 A8 A9 B7 Fk Y Y15 a p u; lia)) B1 B2 B3 B4 B5 B6 B8 B9 A7 A8 aF0 A9
              ltac:((clear - A4 A5 A7 A8 A9 Fk Y Y15 a p u; lia)) ltac:((clear - A4 A5 A7 A8 A9 EMg Fk GKz GV a p u; lia))) as [N1 N2].
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). rewrite A1 in QQ.
  assert (EvZ : Ew (ZfE l Fb) = (1 + Z.of_nat (hdd true)) * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y).
  { rewrite <- Ew_Ev, HEv. change (Z.of_nat (hdd true)) with 0. (clear - Y p; lia). }
  pose proof (wake_sized p true (ZfE l Fb) n G g2 ltac:((clear - A4 A7 A8 A9 Fk a p; lia)) Hok H1 HLn (mod4_of G (3 * mg + 207 * a + 67) ltac:((clear - A4 A5 A7 A8 A9 EG EMg Fk G GKz Y Y15 a p u; (clear - A4 A5 A7 A8 A9 EG EMg Fk G GKz Y Y15 a p u; lia))))) as WS.
  cbv zeta in WS. rewrite (Iwk_Iw (hdd true) p _ Y GKz _ EGz EvZ) in WS.
  change (Z.of_nat (hdd true)) with 0 in *. rewrite Q6, QQ in EvZ. rewrite QQ in WS.
  specialize (WS ltac:((clear - A1 A4 A5 A7 A8 A9 B2 B6 EG EMg EvZ Fk G GKz GV Y Y15 a p u; (clear - A1 A5 A7 A8 A9 B2 B6 EG EMg EvZ Fk G GKz GV Y Y15 a p u; lia))) ltac:((clear - A4 A5 A7 A8 A9 B1 B2 B3 B6 B8 B9 EG EMg EvZ Fk G GKz GV Y Y15 a p u; (clear - A5 A9 B1 B2 B3 B6 B8 B9 EG EMg EvZ Fk G GKz GV Y Y15 a p u; lia))) ltac:((clear - A4 A5 A7 A8 A9 ENf Fk Hg Y Y15 a p u; lia))).
  destruct WS as (Z & n' & ck & B1' & B2' & B3' & B4' & B5' & B6' & B7' & R).
  exists Z, n', ck. unfold V, Iw. fold Y GKz.
  split; [exact B1'|]. split; [exact B2'|]. split; [exact B3'|]. split; [exact B4'|]. split; [exact B5'|]. split; [exact B6'|].
  split; [exact B7'|]. rewrite <- ENf. exact R.
Qed.
End lin3e98_real.

Module lin3e106_cons.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3s7_blk lin3e15_psi lin3e17_word lin3e35_kap lin3e55_off lin3e56_memo
 lin3e63_step lin3e55_chk lin3e76_num lin3e76_stop lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res lin3e21_res lin3e71_step lin3e48_abse
 lin3e9_unit lin3e50_sweep lin3e58_eb lin3e77_real lin3e95_even lin3e95_end lin3e95_wake lin3e51_vseg lin3e51_wakef lin3r20_round lin3c3_marker
 lin3e17_any lin3e98_frz0 lin3e98_real lin3e98_case lin3e82_word lin3e106_width.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation rl := lin3b1_jump.rl.
Local Notation cellsW := lin3s7_blk.cellsW.
Lemma rden_O_cfg q hb w n l r : okG w -> length w = q -> (1 <= idx w)%N ->
  rden (FO q tE, stOf q hb (idx w), n) l r = cfgR l (N.to_nat n) (regP [hdd hb] w) (tc tE *> r).
Proof.
  intros Hok HL H1. unfold rden. destruct (reg_phi q hb w Hok HL H1) as [E1 _].
  change (fst (phiFN (FO q tE) (stOf q hb (idx w)))) with (fst (phiFN (FO q t1) (stOf q hb (idx w)))). rewrite E1.
  change (snd (phiFN (FO q tE) (stOf q hb (idx w)))) with tE. reflexivity.
Qed.
Lemma rden_E_cfg q Z n l r : okG Z -> length Z = q ->
  rden (FE q t1, idx Z, n) l r = cfgR l (N.to_nat n) (regP [] Z) (tc t1 *> r).
Proof. intros Hok HL. unfold rden. destruct (regE_phi q Z Hok HL) as [E1 E2]. rewrite E1, E2. reflexivity. Qed.
Lemma fzB_lf p r : fzB p r = ([S1]^^7 ++ rsL (T1 :: fzr p)) *> r.
Proof. unfold fzB. rewrite rs_rsL, Str_app_assoc. reflexivity. Qed.
Lemma rl_fz p : Nfz p + rl (T1 :: fzr p) = 8 * Lp p + 4 * p + 11.
Proof. pose proof (frz_room0 p) as H. cbn [rl rtl] in *. lia. Qed.
Theorem wake_width q hb w n G p g2 q' Z n' gl : okG w -> length w = q -> (1 <= idx w)%N -> okG Z -> length Z = q' ->
  (forall l rr, rden (FO q tE, stOf q hb (idx w), n) l ([S0]^^G *> fzB p ([S0]^^g2 *> rr)) -[tm]->+
                rden (FE q' t1, idx Z, n') l ([S0]^^gl *> rr)) ->
  N.to_nat n + 6 * q + N.to_nat (cellsW w) + hdd hb + G + 8 * Lp p + 4 * p + 29 + g2 =
  N.to_nat n' + 6 * q' + N.to_nat (cellsW Z) + 9 + gl + Nfz p.
Proof.
  intros Hok HL H1 HokZ HLZ R.
  assert (R' : forall l r, cfgR l (N.to_nat n) (regP [hdd hb] w) ((tc tE ++ [S0]^^G ++ ([S1]^^7 ++ rsL (T1 :: fzr p)) ++ [S0]^^g2) *> r) -[tm]->*
                           cfgR l (N.to_nat n') (regP [] Z) ((tc t1 ++ [S0]^^gl) *> r)).
  { intros l r. specialize (R l r). rewrite (rden_O_cfg q hb w n l _ Hok HL H1), (rden_E_cfg q' Z n' l _ HokZ HLZ), fzB_lf in R.
    rewrite !Str_app_assoc. apply progress_evstep. exact R. }
  apply width_cfgR in R'.
  rewrite (rl_regP [hdd hb] w ltac:(destruct hb; reflexivity)), (rl_regP [] Z eq_refl) in R'.
  rewrite !length_app, !lpow_length, rsL_len in R'. pose proof (rl_fz p) as HF.
  rewrite HL, HLZ in R'. cbn [length tc hc] in R'. destruct hb; cbn [hdd] in *; lia.
Qed.
Theorem eb_width q Z n G h Zc gl : okG Z -> length Z = q ->
  (forall l K r, rden (FE q t1, idx Z, n) (ls l K) ([S0]^^G *> mk6 *> [S0]^^h *> r) -[tm]->+
                 lin3w_wipe.CHr l K (repeat Tp Zc) (fzB q ([S1] *> [S0]^^gl *> r))) ->
  N.to_nat n + 6 * q + N.to_nat (cellsW Z) + G + h + 17 + Nfz q = Zc + gl + 8 * Lp q + 4 * q + 19.
Proof.
  intros Hok HL R.
  assert (R' : forall l r, cfgR (ls l []) (N.to_nat n) (regP [] Z) ((tc t1 ++ [S0]^^G ++ mk6 ++ [S0]^^h) *> r) -[tm]->*
                           lin3w_wipe.CHr l [] (repeat Tp Zc) ((([S1]^^7 ++ rsL (T1 :: fzr q)) ++ [S1] ++ [S0]^^gl) *> r)).
  { intros l r. specialize (R l [] r). rewrite (rden_E_cfg q Z n _ _ Hok HL), fzB_lf in R.
    rewrite !Str_app_assoc. apply progress_evstep. exact R. }
  apply width_cfgR_CHr in R'.
  rewrite (rl_regP [] Z eq_refl), rl_rep in R'.
  rewrite !length_app, !lpow_length, rsL_len in R'. pose proof (rl_fz q) as HF.
  rewrite HL in R'. cbn [length tc hc mk6] in R'. lia.
Qed.
Local Open Scope Z_scope.
Definition ZcGen (ns : N) (cw : N) (hd G0 P0 q0 q g : nat) (need : Z) : Z :=
  Z.of_N ns + Z.of_N cw + Z.of_nat hd + Z.of_nat G0 + Z.of_nat g + need
  + Z.of_N (kapG 2 P0) - Z.of_N (kapG 2 q) + 6 * Z.of_nat q0 + 6 * Z.of_nat P0 - 6 * Z.of_nat q + 18.
Lemma Nfz_kap p : (1 <= p)%nat -> 8 * Z.of_nat (Lp p) - Z.of_nat (Nfz p) = 2 * Z.of_nat p - 1 + Z.of_N (kapG 2 p).
Proof.
  intro Hp. pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5. pose proof (fz_cells p ltac:(lia)) as FC. pose proof (frz_room0 p) as FR. lia.
Qed.
Lemma zc_gen (A : Q * tape) L q0 hb w ns G0 P0 q V (g b h : nat) rr :
  okG w -> length w = q0 -> (1 <= idx w)%N -> (1 <= q)%nat -> (1 <= P0)%nat -> b = Nfz P0 ->
  A -[tm]->+ rden (FO q0 tE, stOf q0 hb (idx w), ns) L ([S0]^^G0 *> fzB P0 ([S0]^^g *> mk6 *> [S0]^^h *> rr)) ->
  (exists Z n' ck, okG Z /\ length Z = q /\ Ew Z + Z.of_N ck = V /\ (ck <= 12 * N.of_nat q)%N /\ (ck mod 4 = 0)%N /\
     forall l r, rden (FO q0 tE, stOf q0 hb (idx w), ns) l ([S0]^^G0 *> fzB P0 ([S0]^^g *> r)) -[tm]->+
                 rden (FE q t1, idx Z, n') l ([S0]^^(g - b - N.to_nat ck) *> r)) ->
  (b + 12 * q <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  let need := 4 * I + 28 + 2 * Z.of_nat (S q) + Z.of_N (gB (S q) 0) + Z.of_N (lin3e58_eb.cOvN (S q)) in
  need <= Z.of_nat h ->
  let Zc := ZcGen ns (cellsW w) (hdd hb) G0 P0 q0 q g need in
  0 <= Zc /\
  A -[tm]->+ lin3w_wipe.CHr L [] (repeat Tp (Z.to_nat Zc)) (fzB q ([S1] *> [S0]^^(Z.to_nat (Z.of_nat h - need)) *> rr)).
Proof.
  intros Hok HL H1 Hq HP0 Eb RA (Z & n' & ck & HokZ & HLZ & HV & Hck & Hm & R) Hg Hg4 I HI1 HI2 Hh need HB Zc.
  pose proof (wake_width q0 hb w ns G0 P0 g q Z n' (g - b - N.to_nat ck) Hok HL H1 HokZ HLZ R) as EQ1.
  set (G := N.of_nat (g - b - N.to_nat ck)).
  assert (HG : (G mod 4 = 1)%N).
  { pose proof (N.div_mod ck 4 ltac:(lia)) as ED. rewrite Hm in ED.
    assert (E : ((g - b) mod 4 = (g - b - N.to_nat ck) mod 4)%nat).
    { replace (g - b)%nat with ((g - b - N.to_nat ck) + N.to_nat (ck / 4) * 4)%nat at 1 by (clear - ED G Hck Hg Hm;lia). apply Nat.Div0.mod_add. }
    unfold G. change 4%N with (N.of_nat 4). rewrite <- Nat2N.inj_mod, <- E, Hg4. reflexivity. }
  assert (EI : Ew Z - Z.of_N G = I) by (unfold I, G; (clear - G HG HV Hck Hg Hm;lia)).
  pose proof (eb_rden q Z n' G (N.of_nat h) HokZ HLZ Hq HG) as EB. cbv zeta in EB. rewrite EI in EB.
  destruct (EB HI1 HI2 ltac:(clear - Hh;lia) ltac:(fold need; (clear - HB need;lia))) as (Zc0 & R2). fold need in R2.
  pose proof (eb_width q Z n' (N.to_nat G) (N.to_nat (N.of_nat h)) Zc0 (Z.to_nat (Z.of_N (N.of_nat h) - need)) HokZ HLZ R2) as EQ2.
  assert (EZ : Z.of_nat Zc0 = Zc).
  { unfold Zc, ZcGen. subst b. unfold G in EQ2. rewrite !Nat2N.id in EQ2. rewrite nat_N_Z in EQ2.
    pose proof (Nfz_kap P0 HP0) as K1. pose proof (Nfz_kap q Hq) as K2.
    clear - EQ1 EQ2 Hg Hck HB K1 K2. lia. }
  split; [(clear - EZ G HG Hm Zc;lia)|]. rewrite <- EZ, Nat2Z.id.
  eapply progress_trans; [exact RA|]. eapply progress_trans; [apply R|].
  specialize (R2 L [] rr). unfold G in R2. rewrite !Nat2N.id, nat_N_Z in R2. exact R2.
Qed.
Theorem zc_even m0 l Fb Ktop W0 r0 g h rr : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb ->
  let p := lp l in let P0 := P0K (m0 + 2) in let nn := (kOf l - i0K (m0 + 2))%nat in
  let rhoa := rk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in let na := nk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Wa := Wk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let G1 := G1F p (ost2 (oE l Fb)) in let F2 := Fb2F p (ost3 (oE l Fb)) in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YF (S (S p)) p G1 F2) (GK (m0 + 2) (kOf l))) + 16 in
  let q := (4 * p + 11)%nat in let b := N.to_nat (bneed P0) in
  let A := lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 in
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> mk6 *> [S0]^^h *> rr ->
  (b + 12 * q <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  let need := 4 * I + 28 + 2 * Z.of_nat (S q) + Z.of_N (gB (S q) 0) + Z.of_N (lin3e58_eb.cOvN (S q)) in
  need <= Z.of_nat h ->
  let Zc := ZcGen (Z.to_N (cntF (S (S p)) p G1 F2) + 3) (cellsW (ZfE l Fb)) 0 (N.to_nat (gapEnd (m0 + 2) nn 4)) P0 (2 * p + 5) q g need in
  0 <= Zc /\
  A -[tm]->+ lin3w_wipe.CHr (LbotE l Fb) [] (repeat Tp (Z.to_nat Zc)) (fzB q ([S1] *> [S0]^^(Z.to_nat (Z.of_nat h - need)) *> rr)).
Proof.
  intros Hm He HR HF p P0 nn rhoa na Wa G1 F2 V q b A HK HW Hrs Hg Hg4 I H1 H2 Hh need HB Zc.
  pose proof (end_even_law m0 l Fb Ktop W0 r0 g (mk6 *> [S0]^^h *> rr) Hm He HR HF) as EL. cbv zeta in EL. specialize (EL HK HW Hrs).
  replace (S (S (lp l)) + lp l + 3)%nat with (2 * lp l + 5)%nat in EL by lia.
  destruct (spec_even m0 l Hm He HR Fb HF) as (_ & Hok & Hi & HLn & _).
  replace (S (S (lp l)) + lp l + 3)%nat with (2 * lp l + 5)%nat in HLn by lia.
  pose proof (Nfz_real (m0 + 2) ltac:(lia)) as ENf. fold P0 in ENf.
  pose proof (wake_even_law m0 l Fb (Z.to_N (cntF (S (S (lp l))) (lp l) G1 F2) + 3)%N (N.of_nat g) Hm He HR HF) as WL. cbv zeta in WL.
  destruct (WL ltac:(fold P0 p; unfold b, q in Hg; lia)) as (Z & n' & ck & B1 & B2 & B3 & B4 & B5 & B6 & B7 & R).
  apply (zc_gen A (LbotE l Fb) (2 * p + 5) true (ZfE l Fb) _ _ P0 q V g b h rr Hok HLn Hi ltac:(unfold q; (clear - Hg b p q;lia)) ltac:(unfold P0, P0K; (clear - Hg b p q;lia)) ltac:(unfold b; (clear - ENf Hg P0 b p q;lia)) EL); try assumption.
  exists Z, n', ck. split; [exact B1|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|]. split; [exact B6|].
  intros l0 r. specialize (R l0 r). rewrite Nat2N.id in R.
  replace (g - b - N.to_nat ck)%nat with (N.to_nat (N.of_nat g - bneed P0 - ck)) by (unfold b; (clear - P0;lia)). exact R.
Qed.
End lin3e106_cons.

Module lin3e106_ev.
Import lin3k_phi lin3b1_jump lin3e16_child lin3s7_blk lin3e23_seq lin3e65_const lin3e55_off lin3e56_memo lin3e63_step lin3e67_step lin3e55_chk
 lin3e36_res lin3e71_step lin3e58_eb lin3e77_real lin3e95_even lin3e95_end lin3e51_wakef lin3r20_round lin3e98_real lin3e106_cons lin3e106_kc
 lin3e72_num lin3e72_run lin3e76_num lin3e76_stop lin3e76_gap lin3e70_chk lin3e70_child lin3e70_step lin3e70_real lin3e65_child lin3e69_lci
 lin3e69_seq lin3e35_cst lin3e35_kap lin3e84_odd.
Local Open Scope Z_scope.
#[local] Set Default Proof Using "All".
Section EvenLevel.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Variable Fb : N.
Hypothesis HF : FbReal m0 l Fb.
Local Notation p := (lp l).
Local Notation a := (aL m0).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation M2 := (S (S (lp l))).
Local Notation EV1 := (EvEF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation EV2 := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation G1s := (G1F (lp l) (ost2 (oE l Fb))).
Local Notation F2s := (Fb2F (lp l) (ost3 (oE l Fb))).
Local Notation F := (FF (2 * lp l + 4)).
Definition KspE : Z := EV1 + 16 * z + 104 * Lm + 1944 * a + 600.
Lemma ksp_even : Z.of_N (Z.to_N (cntF M2 p G1s F2s) + 3) + Z.of_N (lin3s7_blk.cellsW (ZfE l Fb)) = KspE.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (spec_even m0 l Hm He HR Fb HF) as (_ & _ & _ & HLn & _ & _ & EC).
  destruct (even_out_val m0 l Hm He HR Fb HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EF2 & _).
  destruct (lin3e72_num.tailE m0 l Hm He HN HL) as (_ & _ & Eq & _ & _ & EGt & ESt).
  pose proof (qKz_p m0 l Hm He HN HL) as EK.
  destruct (lin3e76_num.factsR m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & _ & V1 & _).
  pose proof (lin3e35_cst.cellsW_le (ZfE l Fb)) as CL. rewrite HLn in CL.
  unfold KspE, cntF. cbv zeta.
  change (G1F (lp l) (ost2 (oE l Fb))) with (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l)) in *.
  rewrite Eq, EGt, ESt, EK. rewrite EC in *.
  set (cw := lin3s7_blk.cellsW (wJF M2 p _ _)) in *. clearbody cw. lia.
Qed.
Lemma Hm1e : (1 <= m0)%nat. Proof. lia. Qed.
Lemma P0e : P0K (m0 + 2) = (2 * p + 3)%nat.
Proof. pose proof HR as (_ & HN & HL & _). exact (lin3e76_gap.P0K_real m0 l Hm1e HN HL). Qed.
Lemma zcgen_even (g : nat) (need : Z) :
  ZcGen (Z.to_N (cntF M2 p G1s F2s) + 3) (lin3s7_blk.cellsW (ZfE l Fb)) 0 (N.to_nat (gapEnd (m0 + 2) (kOf l - i0K (m0 + 2)) 4))
        (P0K (m0 + 2)) (2 * p + 5) (4 * p + 11) g need
  = KspE + 3 * Z.of_N (GK (m0 + 2) (kOf l)) + 16 * Z.of_nat p + 44 + Z.of_nat g + need.
Proof.
  pose proof ksp_even as EK. pose proof (gap_even m0 l Hm He HR) as EG.
  pose proof (kap2_P0 (m0 + 2) ltac:(lia)) as K1. pose proof (kap2_q (m0 + 2) ltac:(lia)) as K2. rewrite P0e in K1, K2.
  replace (2 * (2 * p + 3) + 5)%nat with (4 * p + 11)%nat in K2 by lia.
  unfold ZcGen. rewrite P0e, K1, K2, N_nat_Z, EG. lia.
Qed.
Lemma need_even (I : Z) :
  4 * I + 28 + 2 * Z.of_nat (S (4 * p + 11)) + Z.of_N (gB (S (4 * p + 11)) 0) + Z.of_N (lin3e58_eb.cOvN (S (4 * p + 11)))
  = 4 * I + 12 * Z.of_nat p + 68.
Proof.
  pose proof (gB_Sq0 (m0 + 2) ltac:(lia)) as K1. pose proof (cOvN_Sq (m0 + 2) ltac:(lia)) as K2. rewrite P0e in K1, K2.
  replace (2 * (2 * p + 3) + 5)%nat with (4 * p + 11)%nat in K1, K2 by lia. rewrite K1, K2. lia.
Qed.
Lemma tA_even : 15 * tAzE l =
  22 * F ^ 2 - 120 * (Z.of_nat (2 * p + 4) + 3) * (F + 1) - 127 - 30 * F * (80 * a + 28 - 8 * Z.of_nat p - 30)
  + 5 * (3 * (64 * z + 416 * Lm + 8888 * a + 2714) + 3 * (EV2 - 80 * a - 26) + 2 * F + 60 * Z.of_nat p + 238) + 90.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (lin3e72_num.tailE m0 l Hm He HN HL) as (_ & _ & Eq & _ & _ & EGt & ESt).
  pose proof (qKz_p m0 l Hm He HN HL) as EK. destruct (hb_ok m0 l Hm He HN HL) as (_ & EFb & _).
  pose proof (YzL_all m0 l Hm He HN HL) as EY.
  destruct (N15E_div (lp l) (lc l) (kOf l) (lgA l) (lgB l)) as [w E].
  unfold tAzE. rewrite E. replace (15 * w) with (w * 15) by ring. rewrite Z.div_mul by lia.
  unfold N15E, UcR, cntE in E. cbv zeta in E. rewrite EY, EFb, Eq, EGt, ESt, EK in E.
  replace (15 * (w + 6)) with (15 * w + 90) by ring. rewrite <- E. ring.
Qed.
Lemma F_4 : exists F1, F = 4 * F1 /\ 0 < F1.
Proof.
  exists (4 ^ Z.of_nat (2 * p + 4 + 1)). unfold FF. split; [|apply Z.pow_pos_nonneg; lia].
  replace (Z.of_nat (2 * p + 4 + 2)) with (Z.succ (Z.of_nat (2 * p + 4 + 1))) by lia. rewrite Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma a_mod4 : a mod 4 = 1.
Proof.
  pose proof HR as (_ & HN & HL & _). pose proof (lev_a4 m0 l Hm1e HN HL) as A4.
  replace (S m0) with (2 + (m0 - 1))%nat in A4 by lia. rewrite Nat2Z.inj_add, Z.pow_add_r in A4 by lia. change (4 ^ Z.of_nat 2) with 16 in A4.
  set (X := 4 ^ Z.of_nat (m0 - 1)) in *. clearbody X. lia.
Qed.
Lemma a1_mod4 : aL (S m0) mod 4 = 1.
Proof. unfold aL. cbn [Lp]. lia. Qed.
Lemma Lm_mod4 : Lm mod 4 = 1.
Proof.
  pose proof HR as (_ & HN & HL & _). pose proof (lvE_p3 m0 l Hm He HN HL) as Hp.
  replace (p - 1)%nat with (S (p - 2)) by lia. rewrite LN_S. lia.
Qed.
Lemma EV_mod4 : EV1 mod 4 = 0 /\ EV2 mod 4 = 0.
Proof.
  destruct (even_out_val m0 l Hm He HR Fb HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & _).
  set (u := 4 ^ Z.of_nat (lp l - 1)) in *. set (Fk := 16 ^ Z.of_nat (kOf l - 1)) in *.
  set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *.
  clearbody uu uf ua u. set (e1 := EV1) in *. set (e2 := EV2) in *. clearbody e1 e2. lia.
Qed.
Lemma tA_mod4 : tAzE l mod 4 = 3.
Proof.
  pose proof tA_even as E. destruct F_4 as (F1 & EF & _). destruct EV_mod4 as [_ E2].
  pose proof HR as (_ & HN & HL & _). destruct (lvE_pa m0 l Hm He HN HL) as [Pa _].
  rewrite EF in E.
  replace (22 * (4 * F1) ^ 2) with (4 * (88 * (F1 * F1))) in E by ring.
  replace (120 * (Z.of_nat (2 * p + 4) + 3) * (4 * F1 + 1)) with (4 * (30 * ((Z.of_nat (2 * p + 4) + 3) * (4 * F1 + 1)))) in E by ring.
  replace (30 * (4 * F1) * (80 * a + 28 - 8 * Z.of_nat p - 30)) with (4 * (30 * (F1 * (80 * a + 28 - 8 * Z.of_nat p - 30)))) in E by ring.
  set (X1 := F1 * F1) in *. set (X2 := (_ + 3) * (4 * F1 + 1)) in *. set (X3 := F1 * (_ - 30)) in *.
  set (T := tAzE l) in *. set (e2 := EV2) in *. set (zz := z) in *. set (lm := Lm) in *. set (aa := a) in *.
  clearbody X1 X2 X3 T e2 zz lm aa. lia.
Qed.
Lemma bneed_even : Z.of_N (bneed (P0K (m0 + 2))) = 8 * LN_ (2 * p + 3) + 1 - 3 * Z.of_nat (2 * p + 3) /\ Z.of_N (bneed (P0K (m0 + 2))) mod 4 = 0.
Proof.
  pose proof HR as (_ & HN & HL & _). destruct (lvE_pa m0 l Hm He HN HL) as [Pa _].
  rewrite P0e. unfold bneed. rewrite lin3e0_fastphi.LpF_eq. pose proof (LpN_lin (2 * p + 3)) as HL4. unfold LN_.
  split; [lia|]. set (L := LpN (2 * p + 3)) in *. clearbody L. lia.
Qed.
Definition ClE : Z := KspE + 3 * Z.of_N (GK (m0 + 2) (kOf l)) + 28 * Z.of_nat p + 112.
Definition ZcE (g : nat) (I : Z) : Z := ClE + Z.of_nat g + 4 * I.
Definition LamE (g : nat) (I : Z) : Z := tAzE l - eAz (S m0) - ZcE g I - 1.
Lemma ClE_mod4 : ClE mod 4 = 0.
Proof.
  pose proof HR as (_ & HN & HL & _). destruct (GK_mod4 m0 l (kOf l) Hm1e HN HL) as [gk EG].
  destruct EV_mod4 as [E1 _]. pose proof a_mod4 as Ea. pose proof Lm_mod4 as El.
  unfold ClE, KspE. rewrite EG. set (e1 := EV1) in *. set (zz := z) in *. set (lm := Lm) in *. set (aa := a) in *. clearbody e1 zz lm aa. lia.
Qed.
Lemma ClE_pos : 0 <= ClE.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (lin3e76_num.factsR m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & _ & V1 & _).
  unfold ClE, KspE. pose proof (N2Z.is_nonneg (GK (m0 + 2) (kOf l))). lia.
Qed.
Theorem lamE_mod4 g I : (g mod 4 = 1)%nat -> LamE g I mod 4 = 0.
Proof.
  intro Hg. pose proof ClE_mod4 as EC. pose proof tA_mod4 as ET. pose proof a1_mod4 as Ea.
  assert (Hg' : Z.of_nat g mod 4 = 1) by (change 4 with (Z.of_nat 4); rewrite <- Nat2Z.inj_mod, Hg; reflexivity).
  unfold LamE, ZcE, eAz. set (T := tAzE l) in *. set (C := ClE) in *. set (a1 := aL (S m0)) in *. clearbody T C a1. lia.
Qed.
Lemma g_mod4 (g : nat) : (N.to_nat (bneed (P0K (m0 + 2))) <= g)%nat -> ((g - N.to_nat (bneed (P0K (m0 + 2)))) mod 4 = 1)%nat -> (g mod 4 = 1)%nat.
Proof.
  intros Hb Hg. destruct bneed_even as [_ Eb]. set (b := bneed _) in *. clearbody b.
  assert (Eb' : (N.to_nat b mod 4 = 0)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, N_nat_Z. exact Eb. }
  set (bn := N.to_nat b) in *. clearbody bn. clear Eb.
  pose proof (Nat.div_mod_eq bn 4) as D1. pose proof (Nat.div_mod_eq (g - bn) 4) as D2. pose proof (Nat.div_mod_eq g 4) as D3.
  pose proof (Nat.mod_upper_bound g 4 ltac:(lia)). lia.
Qed.
Lemma zcE_ge g I : 0 <= I -> Z.of_nat g <= ZcE g I.
Proof. intro HI. pose proof ClE_pos. unfold ZcE. lia. Qed.
Lemma zcE_le g I (h : nat) : 4 * I + 12 * Z.of_nat p + 68 <= Z.of_nat h -> ZcE g I <= ClE + Z.of_nat g + Z.of_nat h - 12 * Z.of_nat p - 68.
Proof. intro H. unfold ZcE. lia. Qed.
Theorem zcE_F g I : 0 <= I -> 16 * F <= Z.of_nat g + 1 -> 16 * F <= ZcE g I + 1.
Proof. intros HI HF0. pose proof (zcE_ge g I HI). lia. Qed.
Theorem lamE_ge4 g I (h : nat) : 4 * I + 12 * Z.of_nat p + 68 <= Z.of_nat h ->
  ClE + Z.of_nat g + Z.of_nat h + 4 <= tAzE l + 178 * aL (S m0) + 12 * Z.of_nat p + 120 -> 4 <= LamE g I.
Proof. intros H1 H2. pose proof (zcE_le g I h H1). unfold LamE, eAz. lia. Qed.
End EvenLevel.
End lin3e106_ev.

Module lin3perf_ta.
(* Short forms of tAz (odd level) and tAzE, KspE (even level): powers of 4 and 16 only.
   The definitions run kStop (about p / 2 rounds on numbers of 2 p bits) once per use of kOf. *)
Import lin3k_phi lin3b1_jump lin3e16_child lin3e23_seq lin3e65_const lin3e55_off lin3e29_first lin3e29_chain lin3e56_memo lin3e63_step lin3e65_tp
 lin3e65_child lin3e65_lock lin3e67_step lin3e69_lci lin3e69_seq lin3e69_stop lin3e69_size lin3e69_step lin3e70_chk lin3e70_child lin3e70_step
 lin3e70_real lin3e71_step lin3e72_num lin3e72_run lin3e76_num lin3e35_kap lin3e36_res lin3e106_ev lin3e67_lock.
Local Open Scope Z_scope.
Definition kc (p m0 : nat) : nat := ((p - m0 - 5) / 2 + 1)%nat.
Definition tAoC (p m0 : nat) : Z :=
  let a := aL m0 in let pz := Z.of_nat p in let L := LN_ p in let F := FF (2 * p + 4) in
  let z := (- (3312 + 5760 * a) * 16 ^ Z.of_nat (kc p m0) - 678 - 2310 * a) / 15 in
  let G := 24 * L + z in
  let T := 4 * (3 * L + 1) - 46 * (3 * a + 1) - 4 + 4 ^ Z.of_nat (S (S p)) - G in
  let S := EvES p (T + 2) in
  (UcR (2 * p + 4) (80 * a + 28 - 8 * pz - 30) 4
   + 5 * (3 * (pz + 2 + G + (6 * L + (6 * L - 24 - 6 * pz) / 3) + 12 * pz + 51) + 3 * (S - 80 * a - 22 - 4) + 2 * F + 24 * pz + 103)) / 15 + 6.
Theorem tAz_short m0 l : (1 <= m0)%nat -> NumL l -> LockedL m0 l -> tAz l = tAoC (lp l) m0.
Proof.
  intros Hm HN HL. destruct (G_val m0 l Hm HN HL) as [_ EG]. destruct (EvF_lv m0 l Hm HN HL) as [Ev Ecw].
  destruct (z_closed m0 l Hm HN HL (kOf l)) as [Ez _]. pose proof (kOf_val m0 l Hm HN HL) as Ek.
  destruct (Fb2_val m0 l Hm HN HL) as [EFb _]. pose proof (Yg_val m0 l Hm HN HL) as EY.
  assert (Hp : (1 <= lp l)%nat) by (destruct HN; assumption).
  pose proof (absQ_k (lp l) Hp) as Ea. pose proof (qKv_k (lp l) Hp) as Eq.
  set (z := (- (3312 + 5760 * aL m0) * 16 ^ Z.of_nat (kc (lp l) m0) - 678 - 2310 * aL m0) / 15).
  assert (Z1 : zA (lp l) (lc l) (lgA l) (lgB l) (kOf l) = z).
  { unfold z, kc. rewrite <- Ek, <- Ez. rewrite (Z.mul_comm 15), Z.div_mul by lia. reflexivity. }
  rewrite Z1 in EG.
  unfold tAz, N15f, tAoC. cbv zeta. fold z. rewrite EY, EFb, Ecw, Ea, EG. unfold TsZ. rewrite Ev, EG.
  replace (Z.of_N (lin3e22_chk.qKv (KfL (lp l)))) with ((6 * LN_ (lp l) - 24 - 6 * Z.of_nat (lp l)) / 3)
    by (rewrite <- Eq, (Z.mul_comm 3), Z.div_mul by lia; reflexivity).
  reflexivity.
Qed.
Definition tAeC (p m0 : nat) : Z :=
  let a := aL m0 in let pz := Z.of_nat p in let F := FF (2 * p + 4) in
  let u := 4 ^ Z.of_nat (p - 1) in let Fk := 16 ^ Z.of_nat (kc p m0 - 1) in let Lm := (4 * u - 1) / 3 in
  let z := (- 22272 * Fk - 120 * u - 2310 * a - 678) / 15 in
  let EV2 := (65536 * (u * u) - 182452224 * (u * Fk) - 1505280 * (u * a) - 489216 * u - 76) / 15 in
  (22 * F ^ 2 - 120 * (Z.of_nat (2 * p + 4) + 3) * (F + 1) - 127 - 30 * F * (80 * a + 28 - 8 * pz - 30)
   + 5 * (3 * (64 * z + 416 * Lm + 8888 * a + 2714) + 3 * (EV2 - 80 * a - 26) + 2 * F + 60 * pz + 238) + 90) / 15.
Lemma div_of k x y : 0 < k -> k * x = y -> x = y / k.
Proof. intros H <-. rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. Qed.
Theorem tAzE_short m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> NumL l -> LockedL m0 l -> tAzE l = tAeC (lp l) m0.
Proof.
  intros Hm He HN HL.
  destruct (lin3e72_num.tailE m0 l Hm He HN HL) as (_ & _ & Eq & _ & _ & EGt & ESt).
  pose proof (qKz_p m0 l Hm He HN HL) as EK. destruct (hb_ok m0 l Hm He HN HL) as (_ & EFb & _).
  pose proof (YzL_all m0 l Hm He HN HL) as EY. pose proof (EV2_15 m0 l Hm He HN HL) as E2.
  destruct (atoms m0 l Hm He HN HL) as (_ & _ & A3 & _ & _ & A6 & _).
  assert (Hm1 : (1 <= m0)%nat) by lia. pose proof (kOf_val m0 l Hm1 HN HL) as Ek. fold (kc (lp l) m0) in Ek.
  apply div_of in A6; [|lia]. apply div_of in E2; [|lia].
  destruct (N15E_div (lp l) (lc l) (kOf l) (lgA l) (lgB l)) as [w E].
  unfold tAzE. rewrite E. replace (15 * w) with (w * 15) by ring. rewrite Z.div_mul by lia.
  unfold N15E, UcR, cntE in E. cbv zeta in E. rewrite EY, EFb, Eq, EGt, ESt, EK in E.
  unfold tAeC. cbv zeta. rewrite <- Ek, <- A6, <- E2.
  replace ((4 * 4 ^ Z.of_nat (lp l - 1) - 1) / 3) with (LN_ (lp l - 1)) by (apply div_of; (clear - A3;lia)).
  apply div_of; [(clear;lia)|]. rewrite Z.mul_add_distr_l, <- E. ring.
Qed.
Definition KspC (p m0 : nat) : Z :=
  let a := aL m0 in let u := 4 ^ Z.of_nat (p - 1) in let Fk := 16 ^ Z.of_nat (kc p m0 - 1) in
  (4096 * (u * u) - 11403264 * (u * Fk) - 122880 * (u * a) - 39936 * u - 76) / 15
  + 16 * ((- 22272 * Fk - 120 * u - 2310 * a - 678) / 15) + 104 * ((4 * u - 1) / 3) + 1944 * a + 600.
Theorem KspE_short m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> NumL l -> LockedL m0 l -> KspE m0 l = KspC (lp l) m0.
Proof.
  intros Hm He HN HL. pose proof (EV1_15 m0 l Hm He HN HL) as E1. destruct (atoms m0 l Hm He HN HL) as (_ & _ & A3 & _ & _ & A6 & _).
  assert (Hm1 : (1 <= m0)%nat) by lia. pose proof (kOf_val m0 l Hm1 HN HL) as Ek. fold (kc (lp l) m0) in Ek.
  apply div_of in A6; [|lia]. apply div_of in E1; [|lia]. unfold KspE, KspC. cbv zeta. rewrite <- Ek, <- A6, <- E1.
  replace ((4 * 4 ^ Z.of_nat (lp l - 1) - 1) / 3) with (LN_ (lp l - 1)) by (apply div_of; (clear - A3;lia)). reflexivity.
Qed.
(* nextE with tAzE and kOf as arguments *)
Import lin3d16_seeds lin3d25_comp lin3d26_debris lin3e23_body lin3e57_fun lin3e65_tail lin3e65_use lin3e67_next lin3e70_alg lin3e70_next.
Definition nextEk (m : nat) (l : Lv) (t : Z) (k : nat) : Lv :=
  let mr := [2%N; Z.to_N (3 + mRE (lp l) (lc l) k (lgA l) (lgB l))] ++ deb (lp l) (lc l) (lgA l) (lgB l) k ++ lTkA l in
  let n := (4 * lp l + 10)%nat in let q := (4 * lp l + 11)%nat in
  mkLv n (cstF n) (lin3s9_uo.UoQ q + zAk m) (gBk m) (WB n - 2) ([2%N; Z.to_N (t + eBz m - eAz m)] ++ mr)
    ([2%N; Z.to_N (tokB1Z m); 2%N; Z.to_N t] ++ mr) (Z.to_N (lin3s2_train.pw2 q + 1200 * aL m + 676)) (Z.to_N (WB n - 2)) 0 0.
Lemma nextE_k m l : nextE m l = nextEk m l (tAzE l) (kOf l).
Proof. reflexivity. Qed.
End lin3perf_ta.
