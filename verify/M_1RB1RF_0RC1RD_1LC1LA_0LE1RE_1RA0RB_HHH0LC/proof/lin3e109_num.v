From L3 Require Import d26_to_e65_const d31_to_e16_pi e12_to_e17_bval e19_to_e21_chk e25_to_e74_c0 e26_to_e485_digits e27_to_e28_merge e29_to_e67_alg
 e36_to_e78_old e48_to_e88_norm e55_to_e63_step e56_to_e57_ev e67_to_e72_word e72_climb_to_climb e72_to_e76_stop e77_to_perf_ta e83_to_e89_tokj
 e89_arr_to_arr e89_to_e701_range e98_to_e130_ind m1_to_m2_reent.
From L3 Require lin3e0_fastphi lin3e109_poly.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e35_kap lin3e55_off.
Import lin3e65_const lin3e69_seq lin3e35_kap lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e36_res lin3e36_ar.
Import lin3e56_memo lin3e63_step lin3e72_num lin3e69_stop lin3e76_num lin3e76_gap lin3e35_hcr lin3e36_res lin3e29_chain lin3e71_step lin3e21_res
 lin3e36_resK lin3e83_law lin3e89_arr lin3e89_pop lin3e89_e83 lin3e36_ar.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e51_wakef.
Import lin3e17_law lin3e95_odd lin3e95_even lin3e95_wake lin3e51_vseg lin3e51_wakef lin3e98_inst lin3e109_cst.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Module Q := lin3e109_poly.
Local Open Scope Z_scope.
Lemma tok1_exact ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  15 * tok1 ka (i0K ka + a) =
  22 * (fZ ka * fZ ka) - 30 * (fZ ka * KzK ka a) + 10 * fZ ka + 285 * gZ ka a + 15 * dZK ka + 180 * pZ ka + 613.
Proof.
  intros Hk Hfit Ha.
  pose proof (arr_cert ka nn a Hk Hfit Ha) as C. cbv zeta in C. destruct C as (ct & sf & inc & _ & _ & Es & En & _).
  destruct (arr_vals_e83 ka nn a Hk Hfit Ha) as (_ & _ & ET & _).
  set (n := Z.of_N inc + 3 + Z.of_nat (lin3e21_res.nk (P0K ka) (dK ka) (G0K ka) (S a))) in *.
  assert (S1 : lin3e89_pop.sA ka a = Z.of_N sf) by (unfold lin3e89_pop.sA; rewrite <- Es, Z.mul_comm; apply Z.div_mul; lia).
  assert (N1 : lin3e89_pop.nA ka a = n) by (unfold lin3e89_pop.nA; rewrite <- En, Z.mul_comm; apply Z.div_mul; lia).
  rewrite S1, N1 in ET. unfold sA45, nA3 in *.
  set (ff := fZ ka * fZ ka) in *. set (fk := fZ ka * KzK ka a) in *. lia.
Qed.
Lemma tokJ2_bounds ka i : (2 <= i)%nat ->
  let pz := Z.of_nat (P0K ka) in
  let Yy := 1479 * cqK ka * 16 ^ Z.of_nat i in
  let H := 320 * 2 ^ (4 * pz + 9) + 960 * 2 ^ (pz + 3) - 5 * (Yy * Bq ka) + 64 * (320 * lin3e83_law.uK ka + 103) + Yy in
  H - 256 <= 320 * tokJ ka i 2 <= H.
Proof.
  intros Hi pz Yy H. unfold tokJ. fold (pK ka). change (pK ka) with pz. rewrite !p2_pow.
  assert (EY : 64 * Yq ka i 2 = Yy).
  { unfold Yq, Yy. rewrite p2_pow. change (Z.of_nat (2 - 2)) with 0. rewrite Z.pow_0_r, Z.mul_0_r, Z.sub_0_r, Z.mul_1_r.
    replace (Z.of_nat i) with ((4 * Z.of_nat i - 6 - 2) / 4 + 2) at 2.
    2:{ replace (4 * Z.of_nat i - 6 - 2) with ((Z.of_nat i - 2) * 4) by lia. rewrite Z.div_mul by lia. lia. }
    replace (16 ^ ((4 * Z.of_nat i - 6 - 2) / 4 + 2)) with (64 * 2 ^ (4 * Z.of_nat i - 6)); [ring|].
    replace (4 * Z.of_nat i - 6 - 2) with ((Z.of_nat i - 2) * 4) by lia. rewrite Z.div_mul by lia.
    replace (Z.of_nat i - 2 + 2) with (Z.of_nat i) by lia.
    replace (4 * Z.of_nat i - 6) with (4 * (Z.of_nat i - 2) + 2) by lia.
    rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2 ^ 4) with 16. change (2 ^ 2) with 4.
    replace (Z.of_nat i) with ((Z.of_nat i - 2) + 2) at 2 by lia. rewrite Z.pow_add_r by lia. change (16 ^ 2) with 256. ring. }
  set (y := Yq ka i 2) in *. set (z := 320 * lin3e83_law.uK ka + 103 + y).
  pose proof (Z.div_mod z 5 ltac:(lia)) as D. pose proof (Z.mod_pos_bound z 5 ltac:(clear;lia)) as B.
  set (yb := y * Bq ka) in *. replace (Yy * Bq ka) with (64 * yb) by (unfold yb; rewrite <- EY; ring).
  unfold H. unfold z in *. lia.
Qed.
Section RO.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Notation p := (lp l).
Notation k := (kOf l).
Notation a := (aL m0).
Notation ka := (m0 + 2)%nat.
Notation nn := (kOf l - i0K (m0 + 2) - 1)%nat.
Notation Fi := (16 ^ Z.of_nat (kOf l - 3)).
Notation X := ((3 * aL m0 + 1) * 16 ^ Z.of_nat (kOf l - 3)).
Notation P4 := (4 ^ Z.of_nat (lp l)).
Lemma ro_basic :
  Z.of_nat p = 46 * a + 12 /\ 5 <= a /\ (2 * k + m0 + 3 = p)%nat /\ P4 = 65536 * X /\ 1 <= Fi /\ 16 * Fi <= X /\ 3 * a + 1 <= X /\
  (i0K ka + (nn - 2) = k - 3)%nat /\ (i0K ka + nn = k - 1)%nat /\ (4 <= nn)%nat /\ fitsK ka nn /\ (100 <= k)%nat /\
  P0K ka = (2 * p + 3)%nat /\ 3 * a + 1 = 4 ^ Z.of_nat (S m0).
Proof using Hm Ho HR.
  pose proof HR as (_ & HN & HL & _).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  destruct (kOf_par m0 l Hm HN HL) as [Kp _]. specialize (Kp Ho).
  destruct (pw_k m0 l Hm HN HL) as [Pw _]. specialize (Pw Ho). rewrite (lev_L4 m0 l Hm HN HL) in Pw.
  destruct (fits_odd m0 l Hm HN HL Ho) as (FT & I4 & IK).
  assert (K100 : (100 <= k)%nat) by lia.
  assert (EF : 16 ^ Z.of_nat k = 4096 * Fi).
  { replace (Z.of_nat k) with (3 + Z.of_nat (k - 3)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  assert (F1 : 1 <= Fi) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (EP : P4 = 65536 * X).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r, EF in Pw by lia. lia. }
  assert (I0 : (i0K ka <= m0 + 3)%nat).
  { unfold i0K. pose proof (Nat.Div0.div_le_upper_bound (m0 + 2) 2 (m0 + 1) ltac:(lia)). lia. }
  assert (XF : 16 * Fi <= X) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (XA : 3 * a + 1 <= X).
  { rewrite <- (Z.mul_1_r (3 * a + 1)) at 1. apply Z.mul_le_mono_nonneg_l; lia. }
  split; [exact Pa|]. split; [lia|]. split; [exact Kp|]. split; [exact EP|]. split; [exact F1|]. split; [exact XF|]. split; [exact XA|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact FT|]. split; [exact K100|].
  split; [exact (lin3e76_gap.P0K_real m0 l Hm HN HL) | exact (lev_a4 m0 l Hm HN HL)].
Qed.
Lemma ro_GK : 5 * Z.of_N (GK ka (k - 3)) = Q.G5 65536 X Fi a 1 /\ 5 * Z.of_N (GK ka (k - 1)) = Q.G5 65536 X Fi a 256.
Proof using Hm Ho HR.
  pose proof HR as (_ & HN & HL & _). destruct ro_basic as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & _).
  rewrite !(lin3e76_gap.GK_val m0 l Hm HN HL). rewrite EP.
  assert (E1 : 16 ^ Z.of_nat (k - 1) = 256 * Fi).
  { replace (Z.of_nat (k - 1)) with (2 + Z.of_nat (k - 3)) by lia. rewrite Z.pow_add_r by (clear - K100 N4;lia). reflexivity. }
  rewrite E1. unfold Q.G5, Q.P. split; ring.
Qed.
Lemma ro_g : 75 * gOf ka nn = Q.g75 65536 X Fi a.
Proof using Hm Ho HR.
  pose proof HR as (_ & HN & HL & _). destruct ro_basic as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & _).
  destruct ro_GK as [Ga Gb].
  pose proof (tok1_exact ka nn (nn - 2) ltac:(lia) FT ltac:(lia)) as ET.
  unfold gOf. rewrite I2. rewrite I1 in ET |- *.
  assert (EW : wZ ka = 16 * P4) by (unfold wZ; exact (lin3e76_gap.WK_real m0 l Hm HN HL)).
  assert (Ef : fZ ka = 1024 * (Q.P 65536 X * Q.P 65536 X)) by (unfold fZ, Q.P; rewrite EW, EP; ring).
  assert (Ed : dZK ka = Q.d 65536 X a).
  { unfold dZK. rewrite (lin3e36_res.dZ ka ltac:(lia)). unfold lin3e36_ar.dz. fold (wZ ka). rewrite EW, EP.
    rewrite (lin3e76_gap.lK_real m0 l Hm HN HL). unfold Q.d, Q.P, Q.A. ring. }
  assert (Ep : pZ ka = Q.pZ a) by (unfold pZ, Q.pZ, Q.p; rewrite EP0; lia).
  assert (Eg : 5 * gZ ka (nn - 2) = Q.G5 65536 X Fi a 1) by (unfold gZ; rewrite I1; exact Ga).
  assert (EK : 5 * KzK ka (nn - 2) = Q.K5 65536 X Fi a) by (unfold KzK, Q.K5; rewrite <- Eg, <- Ed, <- Ep; ring).
  assert (ET5 : 75 * tok1 ka (k - 3) = Q.T5 65536 X Fi a).
  { unfold Q.T5. rewrite <- EK, <- Eg, <- Ed, <- Ep. unfold Q.f. rewrite <- Ef.
    set (fk := fZ ka * KzK ka (nn - 2)) in *. set (ff := fZ ka * fZ ka) in *.
    replace (30 * fZ ka * (5 * KzK ka (nn - 2))) with (150 * fk) by (unfold fk; ring). lia. }
  unfold Q.g75. rewrite <- ET5, <- Gb, <- Ep. unfold pZ. clear;lia.
Qed.
Lemma ro_b : 3 * Z.of_N (bneed (P0K ka)) = Q.b3 65536 X a.
Proof using Hm Ho HR.
  destruct ro_basic as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & _).
  unfold bneed. rewrite lin3e0_fastphi.LpF_eq, EP0.
  pose proof (lin3e17_law.LpN_Z (2 * p + 3)) as EL.
  assert (E4 : 4 ^ Z.of_nat (S (2 * p + 3)) = 256 * (P4 * P4)).
  { replace (Z.of_nat (S (2 * p + 3))) with (4 + (Z.of_nat p + Z.of_nat p)) by lia. rewrite !Z.pow_add_r by (clear - Hm K100 Kp N4 Pa XA XF;lia). ring. }
  rewrite E4 in EL. unfold Q.b3, Q.P, Q.p. rewrite <- EP.
  assert (PP : P4 <= P4 * P4) by nia.
  set (pp := P4 * P4) in *. lia.
Qed.
Lemma ro_V Fb0 : 15 * VO m0 l Fb0 = Q.V15 65536 X Fi a true.
Proof using Hm Ho HR.
  pose proof HR as (_ & HN & HL & _). destruct ro_basic as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & _).
  destruct ro_GK as [_ Gb].
  unfold VO, Iw. pose proof (Yodd_val m0 l Hm Ho HR Fb0) as Y15. set (Y := YsZ _ _ _ _) in *.
  rewrite absIseg_eq.
  match goal with |- 15 * (16 * lin3e48_abse.absI ?I _ + 16) = _ => set (Iv := I) end.
  pose proof (absI_dseg 0 (2 * p + 3) Iv) as EA. change (4 ^ Z.of_nat 0) with 1 in EA.
  assert (E4 : 4 ^ Z.of_nat (2 * p + 3) = 64 * (P4 * P4)).
  { replace (Z.of_nat (2 * p + 3)) with (3 + (Z.of_nat p + Z.of_nat p)) by lia. rewrite !Z.pow_add_r by (clear - A5 K100 N4 Pa;lia). ring. }
  assert (E5 : 4 ^ Z.of_nat (2 * p + 4) = 256 * (P4 * P4)).
  { replace (Z.of_nat (2 * p + 4)) with (4 + (Z.of_nat p + Z.of_nat p)) by lia. rewrite !Z.pow_add_r by (first [clear - A5 F1 K100 N4 Pa; lia | clear; lia | lia]). ring. }
  assert (EF : 16 ^ Z.of_nat k = 4096 * Fi).
  { replace (Z.of_nat k) with (3 + Z.of_nat (k - 3)) by (clear - K100 N4;lia). rewrite Z.pow_add_r by (clear - A5 F1 K100 N4 Pa;lia). reflexivity. }
  assert (EI : 15 * Iv = Q.Iw15 65536 X Fi a true).
  { unfold Iv, Q.Iw15, Q.Y15. rewrite <- Gb. rewrite E5. rewrite EF in Y15. unfold Q.P, Q.p. rewrite <- EP.
    set (g := Z.of_N (GK ka (k - 1))) in *. set (pp := P4 * P4) in *. set (pf := P4 * (4096 * Fi)) in *. clear - K100 N4 Pa Y Y15 g pf pp;lia. }
  rewrite E4 in EA. unfold Q.V15. rewrite <- EI. unfold Q.P. rewrite <- EP.
  replace (15 * (16 * lin3e48_abse.absI Iv (dsegN 0 (2 * p + 3)) + 16)) with (16 * (15 * lin3e48_abse.absI Iv (dsegN 0 (2 * p + 3))) + 240) by ring.
  rewrite EA. ring.
Qed.
Lemma ro_h : Q.H0 65536 X Fi a - 256 <= 320 * hOf ka nn <= Q.H0 65536 X Fi a.
Proof using Hm Ho HR.
  pose proof HR as (_ & HN & HL & _).
  destruct ro_basic as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & EA4).
  unfold hOf. rewrite I1. pose proof (tokJ2_bounds ka (k - 3) ltac:(lia)) as B. cbv zeta in B.
  rewrite EP0 in B.
  assert (E1 : 2 ^ (4 * Z.of_nat (2 * p + 3) + 9) = 2097152 * (P4 * P4 * P4 * P4)).
  { replace (4 * Z.of_nat (2 * p + 3) + 9) with (21 + (2 * Z.of_nat p + 2 * Z.of_nat p + 2 * Z.of_nat p + 2 * Z.of_nat p)) by lia.
    rewrite !Z.pow_add_r, !(Z.pow_mul_r 2 2) by (first [clear - Hm K100 Kp N4 Pa XA XF; lia | clear; lia | lia]). change (2 ^ 2) with 4. ring. }
  assert (E2 : 2 ^ (Z.of_nat (2 * p + 3) + 3) = 64 * P4).
  { replace (Z.of_nat (2 * p + 3) + 3) with (6 + 2 * Z.of_nat p) by lia. rewrite Z.pow_add_r, (Z.pow_mul_r 2 2) by (clear - A5 EA4 F1 Hm K100 N4 Pa;lia). reflexivity. }
  assert (EB : Bq ka = Q.Bq 65536 X).
  { unfold Bq, pK. rewrite !p2_pow, EP0. unfold Q.Bq, Q.P. rewrite <- EP.
    replace (3 * Z.of_nat (2 * p + 3) + 7) with (16 + (2 * Z.of_nat p + 2 * Z.of_nat p + 2 * Z.of_nat p)) by lia.
    replace (2 * Z.of_nat (2 * p + 3) + 5) with (11 + (2 * Z.of_nat p + 2 * Z.of_nat p)) by lia.
    replace (Z.of_nat (2 * p + 3) + 2) with (5 + 2 * Z.of_nat p) by lia.
    rewrite !Z.pow_add_r, !(Z.pow_mul_r 2 2) by (first [clear - A5 EA4 F1 Hm K100 N4 Pa; lia | clear; lia | lia]). change (2 ^ 2) with 4. ring. }
  assert (Eu : lin3e83_law.uK ka = 4 * (3 * a + 1)).
  { unfold lin3e83_law.uK. rewrite EA4. replace (Z.of_nat ka) with (Z.succ (Z.of_nat (S m0))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (EY : 1479 * cqK ka * Fi = Q.Yy X Fi) by (unfold cqK, Q.Yy; rewrite Eu; ring).
  rewrite E1, E2, EB, EY, Eu in B.
  assert (EH : Q.H0 65536 X Fi a =
    320 * (2097152 * (P4 * P4 * P4 * P4)) + 960 * (64 * P4) - 5 * (Q.Yy X Fi * Q.Bq 65536 X) + 64 * (320 * (4 * (3 * a + 1)) + 103) + Q.Yy X Fi - 640).
  { unfold Q.H0, Q.c0, Q.A, Q.P. rewrite EP. ring. }
  rewrite EH. lia.
Qed.
End RO.
Section RE.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Let Hm1 : (1 <= m0)%nat. Proof. lia. Qed.
Hypothesis HR : RealL m0 l.
Notation p := (lp l).
Notation k := (kOf l).
Notation a := (aL m0).
Notation ka := (m0 + 2)%nat.
Notation nn := (kOf l - i0K (m0 + 2))%nat.
Notation Fi := (16 ^ Z.of_nat (kOf l - 2)).
Notation X := ((3 * aL m0 + 1) * 16 ^ Z.of_nat (kOf l - 2)).
Notation P4 := (4 ^ Z.of_nat (lp l)).
Lemma re_basic :
  Z.of_nat p = 46 * a + 12 /\ 21 <= a /\ (2 * k + m0 + 4 = p)%nat /\ P4 = 16384 * X /\ 1 <= Fi /\ 64 * Fi <= X /\ 3 * a + 1 <= X /\
  (i0K ka + (nn - 2) = k - 2)%nat /\ (i0K ka + nn = k)%nat /\ (4 <= nn)%nat /\ fitsK ka nn /\ (100 <= k)%nat /\
  P0K ka = (2 * p + 3)%nat /\ 3 * a + 1 = 4 ^ Z.of_nat (S m0).
Proof using Hm He HR.
  pose proof HR as (_ & HN & HL & _).
  pose proof (lev_pa m0 l Hm1 HN HL) as Pa. pose proof (lev_am m0 l Hm1 HN HL) as Am. destruct (lvE_pa m0 l Hm He HN HL) as [_ A21].
  destruct (kOf_par m0 l Hm1 HN HL) as [_ Kp]. specialize (Kp He).
  destruct (pw_k m0 l Hm1 HN HL) as [_ Pw]. specialize (Pw He). rewrite (lev_L4 m0 l Hm1 HN HL) in Pw.
  destruct (fits_even m0 l Hm He HN HL) as (FT & I4 & IK & _).
  assert (K100 : (100 <= k)%nat) by lia.
  assert (EF : 16 ^ Z.of_nat k = 256 * Fi).
  { replace (Z.of_nat k) with (2 + Z.of_nat (k - 2)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  assert (F1 : 1 <= Fi) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (EP : P4 = 16384 * X).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r, EF in Pw by lia. lia. }
  assert (I0 : (i0K ka <= m0 + 3)%nat).
  { unfold i0K. pose proof (Nat.Div0.div_le_upper_bound (m0 + 2) 2 (m0 + 1) ltac:(lia)). lia. }
  assert (XF : 64 * Fi <= X) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (XA : 3 * a + 1 <= X).
  { rewrite <- (Z.mul_1_r (3 * a + 1)) at 1. apply Z.mul_le_mono_nonneg_l; lia. }
  split; [exact Pa|]. split; [lia|]. split; [exact Kp|]. split; [exact EP|]. split; [exact F1|]. split; [exact XF|]. split; [exact XA|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact FT|]. split; [exact K100|].
  split; [exact (lin3e76_gap.P0K_real m0 l Hm1 HN HL) | exact (lev_a4 m0 l Hm1 HN HL)].
Qed.
Lemma re_GK : 5 * Z.of_N (GK ka (k - 2)) = Q.G5 16384 X Fi a 1 /\ 5 * Z.of_N (GK ka k) = Q.G5 16384 X Fi a 256.
Proof using Hm He HR.
  pose proof HR as (_ & HN & HL & _). destruct re_basic as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & _).
  rewrite !(lin3e76_gap.GK_val m0 l Hm1 HN HL). rewrite EP.
  assert (E1 : 16 ^ Z.of_nat k = 256 * Fi).
  { replace (Z.of_nat k) with (2 + Z.of_nat (k - 2)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  rewrite E1. unfold Q.G5, Q.P. split; ring.
Qed.
Lemma re_g : 75 * gOf ka nn = Q.g75 16384 X Fi a.
Proof using Hm He HR.
  pose proof HR as (_ & HN & HL & _). destruct re_basic as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & _).
  destruct re_GK as [Ga Gb].
  pose proof (tok1_exact ka nn (nn - 2) ltac:(lia) FT ltac:(lia)) as ET.
  unfold gOf. rewrite I2. rewrite I1 in ET |- *.
  assert (EW : wZ ka = 16 * P4) by (unfold wZ; exact (lin3e76_gap.WK_real m0 l Hm1 HN HL)).
  assert (Ef : fZ ka = 1024 * (Q.P 16384 X * Q.P 16384 X)) by (unfold fZ, Q.P; rewrite EW, EP; ring).
  assert (Ed : dZK ka = Q.d 16384 X a).
  { unfold dZK. rewrite (lin3e36_res.dZ ka ltac:(lia)). unfold lin3e36_ar.dz. fold (wZ ka). rewrite EW, EP.
    rewrite (lin3e76_gap.lK_real m0 l Hm1 HN HL). unfold Q.d, Q.P, Q.A. ring. }
  assert (Ep : pZ ka = Q.pZ a) by (unfold pZ, Q.pZ, Q.p; rewrite EP0; lia).
  assert (Eg : 5 * gZ ka (nn - 2) = Q.G5 16384 X Fi a 1) by (unfold gZ; rewrite I1; exact Ga).
  assert (EK : 5 * KzK ka (nn - 2) = Q.K5 16384 X Fi a) by (unfold KzK, Q.K5; rewrite <- Eg, <- Ed, <- Ep; ring).
  assert (ET5 : 75 * tok1 ka (k - 2) = Q.T5 16384 X Fi a).
  { unfold Q.T5. rewrite <- EK, <- Eg, <- Ed, <- Ep. unfold Q.f. rewrite <- Ef.
    set (fk := fZ ka * KzK ka (nn - 2)) in *. set (ff := fZ ka * fZ ka) in *.
    replace (30 * fZ ka * (5 * KzK ka (nn - 2))) with (150 * fk) by (unfold fk; ring). lia. }
  unfold Q.g75. rewrite <- ET5, <- Gb, <- Ep. unfold pZ. lia.
Qed.
Lemma re_b : 3 * Z.of_N (bneed (P0K ka)) = Q.b3 16384 X a.
Proof using Hm He HR.
  destruct re_basic as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & _).
  unfold bneed. rewrite lin3e0_fastphi.LpF_eq, EP0.
  pose proof (lin3e17_law.LpN_Z (2 * p + 3)) as EL.
  assert (E4 : 4 ^ Z.of_nat (S (2 * p + 3)) = 256 * (P4 * P4)).
  { replace (Z.of_nat (S (2 * p + 3))) with (4 + (Z.of_nat p + Z.of_nat p)) by lia. rewrite !Z.pow_add_r by lia. ring. }
  rewrite E4 in EL. unfold Q.b3, Q.P, Q.p. rewrite <- EP.
  assert (PP : P4 <= P4 * P4) by (clear; nia).
  set (pp := P4 * P4) in *. lia.
Qed.
Lemma re_V Fb : FbReal m0 l Fb -> 15 * VE m0 l Fb = Q.V15 16384 X Fi a false.
Proof using Hm He HR.
  intro HF. pose proof HR as (_ & HN & HL & _). destruct re_basic as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & _).
  destruct re_GK as [_ Gb].
  unfold VE, Iw. pose proof (Yeven_val m0 l Hm He HR Fb HF) as Y15. set (Y := lin3e55_off.YF _ _ _ _) in *.
  rewrite absIseg_eq.
  match goal with |- 15 * (16 * lin3e48_abse.absI ?I _ + 16) = _ => set (Iv := I) end.
  pose proof (absI_dseg 0 (2 * p + 3) Iv) as EA. change (4 ^ Z.of_nat 0) with 1 in EA.
  assert (E4 : 4 ^ Z.of_nat (2 * p + 3) = 64 * (P4 * P4)).
  { replace (Z.of_nat (2 * p + 3)) with (3 + (Z.of_nat p + Z.of_nat p)) by lia. rewrite !Z.pow_add_r by (first [clear - A5 K100 N4 Pa Y Y15; lia | clear; lia | lia]). ring. }
  assert (E5 : 4 ^ Z.of_nat (2 * p + 4) = 256 * (P4 * P4)).
  { replace (Z.of_nat (2 * p + 4)) with (4 + (Z.of_nat p + Z.of_nat p)) by lia. rewrite !Z.pow_add_r by (first [clear - A5 F1 K100 N4 Pa Y Y15; lia | clear; lia | lia]). ring. }
  assert (EF : 16 ^ Z.of_nat (k - 1) = 16 * Fi).
  { replace (Z.of_nat (k - 1)) with (1 + Z.of_nat (k - 2)) by (clear - K100 N4 Y Y15; lia). rewrite Z.pow_add_r by (first [clear - A5 F1 K100 N4 Pa Y Y15; lia | clear; lia | lia]). reflexivity. }
  assert (EU : P4 = 4 * 4 ^ Z.of_nat (p - 1)).
  { replace (Z.of_nat p) with (Z.succ (Z.of_nat (p - 1))) by (clear - A5 EF F1 K100 N4 Pa; lia). rewrite Z.pow_succ_r by (clear - A5 EF F1 K100 N4 Pa; lia). reflexivity. }
  set (u := 4 ^ Z.of_nat (p - 1)) in *.
  assert (EI : 15 * Iv = Q.Iw15 16384 X Fi a false).
  { unfold Iv, Q.Iw15, Q.Y15. rewrite <- Gb. rewrite E5. rewrite EF in Y15. unfold Q.P, Q.p. rewrite <- EP. rewrite EU.
    set (g := Z.of_N (GK ka k)) in *. clearbody u g. clear EA. clear - A5 EF K100 N4 Pa XF Y Y15;lia. }
  
 Local Opaque lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e48_abse.absI lin3e51_vseg.dsegN lin3e55_off.YF Z.pow.
 rewrite E4 in EA. unfold Q.V15. rewrite <- EI. unfold Q.P. rewrite <- EP.
  replace (15 * (16 * lin3e48_abse.absI Iv (dsegN 0 (2 * p + 3)) + 16)) with (16 * (15 * lin3e48_abse.absI Iv (dsegN 0 (2 * p + 3))) + 240) by ring.
  rewrite EA. ring.
Qed.
Local Transparent lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e48_abse.absI lin3e51_vseg.dsegN lin3e55_off.YF Z.pow.
Lemma re_h : Q.H0 16384 X Fi a - 256 <= 320 * hOf ka nn <= Q.H0 16384 X Fi a.
Proof using Hm He HR.
  pose proof HR as (_ & HN & HL & _).
  destruct re_basic as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & EA4).
  unfold hOf. rewrite I1. pose proof (tokJ2_bounds ka (k - 2) ltac:(lia)) as B. cbv zeta in B.
  rewrite EP0 in B.
  assert (E1 : 2 ^ (4 * Z.of_nat (2 * p + 3) + 9) = 2097152 * (P4 * P4 * P4 * P4)).
  { replace (4 * Z.of_nat (2 * p + 3) + 9) with (21 + (2 * Z.of_nat p + 2 * Z.of_nat p + 2 * Z.of_nat p + 2 * Z.of_nat p)) by lia.
    rewrite !Z.pow_add_r, !(Z.pow_mul_r 2 2) by (first [clear - A5 Hm1 K100 N4 Pa; lia | clear; lia | lia]). change (2 ^ 2) with 4. ring. }
  assert (E2 : 2 ^ (Z.of_nat (2 * p + 3) + 3) = 64 * P4).
  { replace (Z.of_nat (2 * p + 3) + 3) with (6 + 2 * Z.of_nat p) by lia. rewrite Z.pow_add_r, (Z.pow_mul_r 2 2) by (clear - A5 EA4 F1 Hm1 K100 N4 Pa;lia). reflexivity. }
  assert (EB : Bq ka = Q.Bq 16384 X).
  { unfold Bq, pK. rewrite !p2_pow, EP0. unfold Q.Bq, Q.P. rewrite <- EP.
    replace (3 * Z.of_nat (2 * p + 3) + 7) with (16 + (2 * Z.of_nat p + 2 * Z.of_nat p + 2 * Z.of_nat p)) by lia.
    replace (2 * Z.of_nat (2 * p + 3) + 5) with (11 + (2 * Z.of_nat p + 2 * Z.of_nat p)) by lia.
    replace (Z.of_nat (2 * p + 3) + 2) with (5 + 2 * Z.of_nat p) by lia.
    rewrite !Z.pow_add_r, !(Z.pow_mul_r 2 2) by (first [clear - A5 EA4 F1 Hm1 K100 N4 Pa; lia | clear; lia | lia]). change (2 ^ 2) with 4. ring. }
  assert (Eu : lin3e83_law.uK ka = 4 * (3 * a + 1)).
  { unfold lin3e83_law.uK. rewrite EA4. replace (Z.of_nat ka) with (Z.succ (Z.of_nat (S m0))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (EY : 1479 * cqK ka * Fi = Q.Yy X Fi) by (unfold cqK, Q.Yy; rewrite Eu; ring).
  rewrite E1, E2, EB, EY, Eu in B.
  assert (EH : Q.H0 16384 X Fi a =
    320 * (2097152 * (P4 * P4 * P4 * P4)) + 960 * (64 * P4) - 5 * (Q.Yy X Fi * Q.Bq 16384 X) + 64 * (320 * (4 * (3 * a + 1)) + 103) + Q.Yy X Fi - 640).
  { unfold Q.H0, Q.c0, Q.A, Q.P. rewrite EP. ring. }
  rewrite EH. lia.
Qed.
End RE.
