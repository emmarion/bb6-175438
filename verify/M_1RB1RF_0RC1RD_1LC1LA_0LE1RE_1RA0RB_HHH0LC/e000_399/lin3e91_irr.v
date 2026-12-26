From L3 Require lin3e0_fastphi lin3e17_law.
From L3 Require Import lin3b1_jump lin3d25_comp lin3d27_death lin3e65_const lin3e69_lci lin3e35_kap lin3e74_cyc lin3e74_ctr.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e22_chk lin3e22_stop lin3e23_seq lin3e23_end lin3e56_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e71_step lin3e48_abse lin3e17_val.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma absI_aff hs : forall I, absI I hs = 4 ^ Z.of_nat (length hs) * I + absI 0 hs.
Proof.
  induction hs as [|h hs IH]; intro I; [cbn [absI length]; change (4 ^ Z.of_nat 0) with 1; lia|].
  cbn [absI length]. rewrite (IH (4 * I + 4 - Z.of_N h)), (IH (4 * 0 + 4 - Z.of_N h)).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.
Lemma absI_dts q : 15 * absI 0 (dtsN q) = 30 * (4 ^ Z.of_nat q - 1) - 8 * (16 ^ Z.of_nat q - 1).
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [dtsN absI]. rewrite absI_aff, dtsN_length, lin3e0_fastphi.LpF_eq.
  pose proof (lin3e17_law.LpN_Z q) as EL. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia.
  rewrite N2Z.inj_mul. change (Z.of_N 6) with 6.
  assert (E16 : 16 ^ Z.of_nat q = 4 ^ Z.of_nat q * 4 ^ Z.of_nat q).
  { rewrite <- Z.pow_mul_l. reflexivity. }
  set (u := 4 ^ Z.of_nat q) in *. set (w := 16 ^ Z.of_nat q) in *. set (A := absI 0 (dtsN q)) in *. set (LL := Z.of_N (LpN q)) in *.
  clearbody u w A LL. nia.
Qed.
Section Irr.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Hypothesis HNA2 : lNA l <= WB (lp l) - 2.
Hypothesis HSB : Z.of_N (lgSB l) <= 16 ^ Z.of_nat (lp l).
Variables (jw0 j0 : nat).
Hypothesis HW : winsB (lp l) (m0 + 5) jw0 (m0 + 2) j0 = true.
Local Notation p := (lp l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation x0 := (lin3e23_end.x0N (m0 + 2)).
Local Notation HNl := (HNl m0 l HR).
Local Notation HLl := (HLl m0 l HR).
Definition Fb1I (Fb : N) (hs : list N) : Z :=
  16 * absI (EvEK p x0 - Z.of_N (Fb - 4)) hs + Z.of_N Fb + Z.of_N (sumN hs) + 2 * Z.of_nat (length hs)
  - 24 * L + 15 * Z.of_nat p - 530 * a - 43.
Definition gDeath (Fb : N) (hs : list N) : Z :=
  Fb1I Fb hs - EvEK p (xqN kap 0) - 6 * Z.of_nat p - 24 - lin3d25_comp.Uout (P0K kap) - lin3d27_death.Kd (P0K kap).
Lemma absI_big Fb q : (4 <= q)%nat -> Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  80 * Q <= absI (EvEK p x0 - Z.of_N (Fb - 4)) (dtsN q).
Proof using Hm HR.
  clear HSB HNA2 HW. intros Hq HI. rewrite absI_aff, dtsN_length. pose proof (absI_dts q) as E.
  pose proof (Q_big m0 l Hm HNl HLl) as QG. pose proof (P4_big m0 l Hm HNl HLl) as PG.
  assert (E16 : 16 ^ Z.of_nat q = 4 ^ Z.of_nat q * 4 ^ Z.of_nat q) by (rewrite <- Z.pow_mul_l; reflexivity).
  assert (H4 : 256 <= 4 ^ Z.of_nat q) by (change 256 with (4 ^ 4); apply Z.pow_le_mono_r; lia).
  set (u := 4 ^ Z.of_nat q) in *. set (w := 16 ^ Z.of_nat q) in *. set (A := absI 0 (dtsN q)) in *.
  set (I0 := EvEK p x0 - Z.of_N (Fb - 4)) in *. set (qq := Q) in *.
  assert (HI0 : u + qq <= I0) by (unfold I0; lia).
  assert (0 <= qq) by lia.
  clearbody u w A I0 qq. nia.
Qed.
End Irr.
