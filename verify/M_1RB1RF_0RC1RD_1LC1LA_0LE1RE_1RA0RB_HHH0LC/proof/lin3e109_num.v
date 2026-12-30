From L3 Require Import c4_to_e30_gen d0_to_e18_cycle d25_to_s5_absorb d27_to_d36_late e0_to_e0_fastphi e15_to_e17_bval e17_to_e54_endl
 e21_to_e196_balance e25_to_e67_next e35_to_e702_origin e56_to_e71_step e63_to_e72_lev e72_climb_to_climb e72_to_e76_num e77_to_e98_inst
 e83_to_e105_model e89_to_e493_accept e9_to_e16_pi.
From L3 Require lin3e109_poly.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e35_kap lin3e55_off.
Import lin3e65_const lin3e69_seq lin3e35_kap lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e76_gap lin3e36_ar.
Import lin3e56_memo lin3e63_step lin3e72_num lin3e69_stop lin3e76_num lin3e76_gap lin3e35_hcr lin3e36_res lin3e29_chain lin3e71_step lin3e21_res
 lin3e36_resK lin3e83_law lin3e89_arr lin3e89_tokj lin3e36_ar.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e95_wake.
Import lin3e17_law lin3e95_odd lin3e95_even lin3e95_wake lin3e51_vseg lin3e51_wakef lin3e98_inst lin3e109_cst.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Module Q := lin3e109_poly.
(* The prices depend on the index two positions before the last gap.
   The two parities choose different indices, but in either case the
   second power of 16 is exactly 256 times the first. *)
Section Prices.
Variables (m0 : nat) (l : Lv) (nn i : nat) (C : Z).
Notation ka := (m0 + 2)%nat.
Notation p := (lp l).
Notation a := (aL m0).
Notation Fi := (16 ^ Z.of_nat i).
Notation X := ((3 * a + 1) * Fi).
Notation P4 := (4 ^ Z.of_nat p).
Lemma prices : (1 <= m0)%nat -> RealL m0 l -> (4 <= nn)%nat ->
  (i0K ka + (nn - 2) = i)%nat -> P4 = C * X ->
  5 * Z.of_N (GK ka (i0K ka + nn)) = Q.G5 C X Fi a 256 /\
  75 * gOf ka nn = Q.g75 C X Fi a /\
  3 * Z.of_N (bneed (P0K ka)) = Q.b3 C X a /\
  320 * hOf ka nn = Q.H0 C X Fi a.
Proof.
  intros Hm (_ & HN & HL & _) N4 I1 EP.
  pose proof (lev_pa m0 l Hm HN HL) as Pa.
  pose proof (lin3e76_gap.P0K_real m0 l Hm HN HL) as EP0.
  assert (Ga : 5 * Z.of_N (GK ka i) = Q.G5 C X Fi a 1).
  { rewrite (lin3e76_gap.GK_val m0 l Hm HN HL), EP. unfold Q.G5, Q.P. ring. }
  assert (Gb : 5 * Z.of_N (GK ka (i0K ka + nn)) = Q.G5 C X Fi a 256).
  { rewrite (lin3e76_gap.GK_val m0 l Hm HN HL), EP.
    replace (Z.of_nat (i0K ka + nn)) with (2 + Z.of_nat i) by lia.
    rewrite Z.pow_add_r by lia. change (16 ^ 2) with 256. unfold Q.G5, Q.P. ring. }
  split; [exact Gb|]. split.
  - pose proof (tok1_15 ka (i0K ka + (nn - 2)) ltac:(lia)) as ET.
    unfold tok15, fee15, price_at in ET. unfold gOf. rewrite I1 in ET |- *.
    assert (EW : wZ ka = 16 * P4) by (unfold wZ; exact (lin3e76_gap.WK_real m0 l Hm HN HL)).
    assert (Ef : fZ ka = Q.f C X) by (unfold fZ, Q.f, Q.P; rewrite EW, EP; ring).
    assert (Ed : dZK ka = Q.d C X a).
    { unfold dZK. rewrite (lin3e36_res.dZ ka ltac:(lia)). unfold lin3e36_ar.dz. fold (wZ ka). rewrite EW, EP.
      rewrite (lin3e76_gap.lK_real m0 l Hm HN HL). unfold Q.d, Q.P, Q.A. ring. }
    assert (Ep : pZ ka = Q.pZ a) by (unfold pZ, Q.pZ, Q.p; rewrite EP0; lia).
    unfold Q.g75, Q.T5, Q.K5. rewrite <- Ga, <- Gb, <- Ed, <- Ep, <- Ef. unfold pZ in *. lia.
  - split.
    + unfold bneed. rewrite lin3e0_fastphi.LpF_eq, EP0.
      pose proof (lin3e17_law.LpN_Z (2 * p + 3)) as EL.
      replace (S (2 * p + 3)) with (2 * p + 4)%nat in EL by lia.
      rewrite double_power in EL. unfold Q.b3, Q.P, Q.p. rewrite <- EP.
      pose proof (lin3e69_easy.LpN_16 (2 * p + 3) ltac:(lia)).
      lia.
    + unfold hOf. rewrite I1.
      pose proof (lin3e105_model.token_exact ka i 2 ltac:(lia)) as T. cbv zeta in T.
      assert (A : 2 ^ pK ka = 8 * P4).
      { unfold pK. rewrite EP0. replace (Z.of_nat (2*p+3)) with (3 + 2 * Z.of_nat p) by lia.
        rewrite Z.pow_add_r, Z.pow_mul_r by lia. reflexivity. }
      assert (U : lin3e83_law.uK ka = 4 * (3 * a + 1)).
      { unfold lin3e83_law.uK. rewrite (lev_a4 m0 l Hm HN HL).
        replace (Z.of_nat ka) with (Z.succ (Z.of_nat (S m0))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
      assert (Y : 64 * Yq ka i 2 = Q.Yy X Fi).
      { rewrite Yq2 by lia. unfold cqK, Q.Yy. rewrite U. ring. }
      rewrite A, U in T. unfold Q.H0, Q.Bq, Q.P, Q.c0, Q.A. rewrite <- Y, <- EP. clear - T. lia.
Qed.
End Prices.
Lemma value C X Fi a j Y G p :
  4 ^ Z.of_nat p = C * X -> Z.of_nat p = Q.p a ->
  5 * Z.of_N G = Q.G5 C X Fi a 256 -> 15 * Y = Q.Y15 C X Fi a j ->
  15 * (16 * absIseg 0 (2 * p + 3) (Iw p Y G) + 16) = Q.V15 C X Fi a j.
Proof.
  intros EP Pa Gb Y15. change (C * X) with (Q.P C X) in EP.
  assert (EI : 15 * Iw p Y G = Q.Iw15 C X Fi a j).
  { unfold Iw, Q.Iw15. rewrite double_power, EP, Pa, <- Gb, <- Y15.
    change (4 ^ Z.of_nat 4) with 256. ring. }
  rewrite absIseg_eq. unfold Q.V15. rewrite <- EI.
  replace (15 * (16 * lin3e48_abse.absI (Iw p Y G) (dsegN 0 (2 * p + 3)) + 16))
    with (16 * (15 * lin3e48_abse.absI (Iw p Y G) (dsegN 0 (2 * p + 3))) + 240) by ring.
  rewrite absI_dseg, double_power, EP. change (4 ^ Z.of_nat 0) with 1. change (4 ^ Z.of_nat 3) with 64. ring.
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
  destruct (fits_odd m0 l Hm HN HL Ho) as (FT & I4 & IK).
  assert (K100 : (100 <= k)%nat) by lia.
  assert (F1 : 1 <= Fi) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (EP : P4 = 65536 * X).
  { rewrite (pw_i m0 l Hm HN HL). change 65536 with (4 ^ 8).
    rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (I0 : (i0K ka <= m0 + 3)%nat).
  { unfold i0K. pose proof (Nat.Div0.div_le_upper_bound (m0 + 2) 2 (m0 + 1) ltac:(lia)). lia. }
  assert (XF : 16 * Fi <= X) by (apply Z.mul_le_mono_nonneg_r; clear - Hm Am;lia).
  assert (XA : 3 * a + 1 <= X).
  { rewrite <- (Z.mul_1_r (3 * a + 1)) at 1. apply Z.mul_le_mono_nonneg_l; lia. }
  split; [exact Pa|]. split; [lia|]. split; [exact Kp|]. split; [exact EP|]. split; [exact F1|]. split; [exact XF|]. split; [exact XA|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact FT|]. split; [exact K100|].
  split; [exact (lin3e76_gap.P0K_real m0 l Hm HN HL) | exact (lev_a4 m0 l Hm HN HL)].
Qed.
Lemma odd_prices :
  75 * gOf ka nn = Q.g75 65536 X Fi a /\
  3 * Z.of_N (bneed (P0K ka)) = Q.b3 65536 X a /\
  15 * VO m0 l = Q.V15 65536 X Fi a true /\
  320 * hOf ka nn = Q.H0 65536 X Fi a.
Proof using Hm Ho HR.
  destruct ro_basic as (Pa & _ & _ & EP & _ & _ & _ & I1 & I2 & N4 & FT & K100 & _).
  destruct (prices m0 l nn _ _ Hm HR N4 I1 EP) as (Gb & Eg & Eb & Eh).
  rewrite I2 in Gb. split; [exact Eg|]. split; [exact Eb|]. split; [|exact Eh].
  unfold VO. apply (value _ _ _ _ _ _ _ _ EP Pa Gb).
  pose proof (Yodd_val m0 l Hm Ho HR) as Y15.
  replace (16 ^ Z.of_nat k) with (4096 * Fi) in Y15.
  - unfold Q.Y15, Q.P. rewrite <- EP. exact Y15.
  - replace (Z.of_nat k) with (3 + Z.of_nat (k - 3)) by lia.
    rewrite Z.pow_add_r by lia. reflexivity.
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
  destruct (fits_even m0 l Hm He HN HL) as (FT & I4 & IK & _).
  assert (K100 : (100 <= k)%nat) by lia.
  assert (F1 : 1 <= Fi) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (EP : P4 = 16384 * X).
  { rewrite (pw_i m0 l Hm1 HN HL). change 16384 with (4 ^ 7).
    rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (I0 : (i0K ka <= m0 + 3)%nat).
  { unfold i0K. pose proof (Nat.Div0.div_le_upper_bound (m0 + 2) 2 (m0 + 1) ltac:(lia)). lia. }
  assert (XF : 64 * Fi <= X) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (XA : 3 * a + 1 <= X).
  { rewrite <- (Z.mul_1_r (3 * a + 1)) at 1. apply Z.mul_le_mono_nonneg_l; lia. }
  split; [exact Pa|]. split; [lia|]. split; [exact Kp|]. split; [exact EP|]. split; [exact F1|]. split; [exact XF|]. split; [exact XA|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact FT|]. split; [exact K100|].
  split; [exact (lin3e76_gap.P0K_real m0 l Hm1 HN HL) | exact (lev_a4 m0 l Hm1 HN HL)].
Qed.
Lemma even_read :
  15 * lin3e55_off.YF (S (S p)) p (lin3e76_res.counterG l) (lin3e76_res.counterF l) = Q.Y15 16384 X Fi a false.
Proof using Hm He HR.
  destruct re_basic as (Pa & _ & _ & EP & _ & _ & _ & _ & _ & _ & _ & K100 & _).
  pose proof (Yeven_val m0 l Hm He HR) as Y15.
  assert (EF : 16 ^ Z.of_nat (k - 1) = 16 * Fi).
  { replace (Z.of_nat (k - 1)) with (1 + Z.of_nat (k - 2)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  assert (EU : P4 = 4 * 4 ^ Z.of_nat (p - 1)).
  { replace (Z.of_nat p) with (Z.succ (Z.of_nat (p - 1))) by (clear - Pa; lia). rewrite Z.pow_succ_r by lia. reflexivity. }
  rewrite EF in Y15. unfold Q.Y15, Q.P. rewrite <- EP, EU, Y15. ring.
Qed.
Lemma even_prices :
  5 * Z.of_N (GK ka k) = Q.G5 16384 X Fi a 256 /\
  75 * gOf ka nn = Q.g75 16384 X Fi a /\
  3 * Z.of_N (bneed (P0K ka)) = Q.b3 16384 X a /\
  15 * VE m0 l = Q.V15 16384 X Fi a false /\
  320 * hOf ka nn = Q.H0 16384 X Fi a.
Proof using Hm He HR.
  destruct re_basic as (Pa & _ & _ & EP & _ & _ & _ & I1 & I2 & N4 & FT & K100 & _).
  destruct (prices m0 l nn _ _ Hm1 HR N4 I1 EP) as (Gb & Eg & Eb & Eh).
  rewrite I2 in Gb. split; [exact Gb|]. split; [exact Eg|]. split; [exact Eb|]. split; [|exact Eh].
  unfold VE. apply (value _ _ _ _ _ _ _ _ EP Pa Gb). exact even_read.
Qed.
End RE.
