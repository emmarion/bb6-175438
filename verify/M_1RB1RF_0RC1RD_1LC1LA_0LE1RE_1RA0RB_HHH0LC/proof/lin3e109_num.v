From L3 Require Import d27_to_d36_late e15_to_e17_bval e17_to_e54_endl e21_to_e196_balance e25_to_e67_next e63_to_e72_lev e72_climb_to_climb
 e77_to_e98_inst e83_to_e105_model e89_to_e493_accept.
From L3 Require lin3e109_poly.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e35_kap.
Import lin3e65_const lin3e69_seq lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e76_gap lin3e36_ar.
Import lin3e56_memo lin3e72_num lin3e76_gap lin3e36_res lin3e67_step lin3e83_law lin3e89_arr lin3e89_tokj.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e95_wake.
Import lin3e95_wake lin3e51_vseg lin3e51_wakef lin3e98_inst lin3e109_cst.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Module Q := lin3e109_poly.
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
(* THE NUMBERS OF A LEVEL. All are polynomials in a = 1 + 4 + .. and in the power Fi of 16 at the last gap but two. The
   parity of the level enters by the factor C between 4 ^ lp and (3 a + 1) Fi, and by the value of the stop. *)
Section Level.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Notation ka := (m0 + 2)%nat.
Notation p := (lp l).
Notation a := (aL m0).
Notation P4 := (4 ^ Z.of_nat (lp l)).
Definition lastPow : Z := 16 ^ Z.of_nat (listEnd (m0 + 2) - 2).
Definition headX : Z := (3 * aL m0 + 1) * lastPow.
Notation C := (if Nat.even m0 then 16384 else 65536).
Notation c := (if Nat.even m0 then 64 else 16).
Lemma level_size :
  Z.of_nat p = 46 * a + 12 /\ (if Nat.even m0 then 21 else 5) <= a /\ P4 = C * headX /\ 1 <= lastPow /\
  c * lastPow <= headX /\ 3 * a + 1 <= headX /\ P0K ka = (2 * p + 3)%nat /\ 3 * a + 1 = 4 ^ Z.of_nat (S m0).
Proof using Hm HL.
  pose proof (P0K_real m0 l Hm HL) as P0. pose proof (lev_pa m0 l Hm HL) as Pa. pose proof (lev_am m0 l Hm HL) as Am.
  pose proof (lin3e78_old.list_long ka ltac:(lia)) as LL. pose proof (lin3e78_old.strip_length ka ltac:(lia)) as E.
  replace (Nat.even ka) with (Nat.even m0) in E by (rewrite Nat.add_comm; reflexivity).
  assert (A : (if Nat.even m0 then 21 else 5) <= a).
  { destruct (Nat.even m0) eqn:Ev; [|lia].
    assert (H2 : (2 <= m0)%nat) by (destruct m0 as [|[|m]]; [lia|discriminate Ev|lia]). exact (proj2 (lvE_pa m0 l H2 Ev HL)). }
  assert (F1 : 1 <= lastPow) by (apply (Z.pow_le_mono_r 16 0); lia).
  split; [exact Pa|]. split; [exact A|]. split.
  { unfold headX, lastPow. rewrite (pw_i m0 l Hm HL).
    replace C with (4 ^ (if Nat.even m0 then 7 else 8)) by (destruct (Nat.even m0); reflexivity).
    rewrite <- Z.pow_add_r by (destruct (Nat.even m0); lia). f_equal. destruct (Nat.even m0); lia. }
  split; [exact F1|]. split; [apply Z.mul_le_mono_nonneg_r; [lia|destruct (Nat.even m0); lia]|].
  split; [unfold headX; nia|]. split; [exact P0|exact (lev_a4 m0 l Hm HL)].
Qed.
Lemma stop_num : 15 * lin3e76_res.stopY m0 l = Q.Y15 C headX lastPow a (Nat.odd m0).
Proof using Hm HL.
  destruct level_size as (Pa & _ & EP & _). pose proof (lin3e76_res.stop_val m0 l Hm HL) as Y. pose proof (list_end m0 l Hm HL) as LE.
  pose proof (lin3e78_old.list_long ka ltac:(lia)) as LL.
  assert (EW : 16 ^ Z.of_nat (lin3e76_res.lastJ m0 l) = 4096 * lastPow).
  { unfold lastPow, lin3e76_res.lastJ. change 4096 with (16 ^ 3). rewrite <- Z.pow_add_r by lia. f_equal. rewrite LE in *. destruct (Nat.even m0); lia. }
  rewrite Y, EW. unfold Q.Y15, Q.P, lin3e76_res.visitC, Nat.odd. rewrite <- EP. destruct (Nat.even m0); cbn [negb]; ring.
Qed.
Theorem prices :
  5 * Z.of_N (GK ka (listEnd ka)) = Q.G5 C headX lastPow a 256 /\
  75 * gOf ka = Q.g75 C headX lastPow a /\
  3 * Z.of_N (bneed (P0K ka)) = Q.b3 C headX a /\
  15 * stopV m0 l = Q.V15 C headX lastPow a (Nat.odd m0) /\
  320 * hOf ka = Q.H0 C headX lastPow a.
Proof using Hm HL.
  destruct level_size as (Pa & _ & EP & _ & _ & _ & EP0 & A4). pose proof stop_num as Y15.
  pose proof (lin3e78_old.list_long ka ltac:(lia)) as LL.
  unfold gOf, hOf, stopV, headX, lastPow in *. set (nn := listEnd ka) in *. clearbody nn.
  destruct nn as [|[|i]]; [lia|lia|]. replace (S (S i) - 2)%nat with i in * by lia.
  set (Fi := 16 ^ Z.of_nat i) in *. set (X := (3 * a + 1) * Fi) in *. set (C0 := C) in *.
  assert (Ga : 5 * Z.of_N (GK ka i) = Q.G5 C0 X Fi a 1).
  { rewrite (GK_val m0 l Hm HL), EP. unfold Q.G5, Q.P, X, Fi. ring. }
  assert (Gb : 5 * Z.of_N (GK ka (S (S i))) = Q.G5 C0 X Fi a 256).
  { rewrite (GK_val m0 l Hm HL), EP. replace (Z.of_nat (S (S i))) with (2 + Z.of_nat i) by lia.
    rewrite Z.pow_add_r by lia. change (16 ^ 2) with 256. unfold Q.G5, Q.P, X, Fi. ring. }
  split; [exact Gb|]. split; [|split; [|split; [exact (value _ _ _ _ _ _ _ _ EP Pa Gb Y15)|]]].
  - pose proof (tok1_15 ka i ltac:(lia)) as ET.
    unfold tok15, fee15, price_at in ET.
    assert (EW : wZ ka = 16 * P4) by (unfold wZ; exact (WK_real m0 l Hm HL)).
    assert (Ef : fZ ka = Q.f C0 X) by (unfold fZ, Q.f, Q.P; rewrite EW, EP; ring).
    assert (Ed : dZK ka = Q.d C0 X a).
    { unfold dZK. rewrite (lin3e36_res.dZ ka ltac:(lia)). unfold lin3e36_ar.dz. fold (wZ ka). rewrite EW, EP.
      rewrite (lK_real m0 l Hm HL). unfold Q.d, Q.P, Q.A. ring. }
    assert (Ep : pK ka = Q.pZ a) by (unfold pK, Q.pZ, Q.p; rewrite EP0; lia).
    unfold Q.g75, Q.T5, Q.K5. rewrite <- Ga, <- Gb, <- Ed, <- Ep, <- Ef. unfold pK in *. lia.
  - unfold bneed. rewrite EP0.
    pose proof (lin3e17_law.LpN_Z (2 * p + 3)) as EL.
    replace (S (2 * p + 3)) with (2 * p + 4)%nat in EL by lia.
    rewrite double_power in EL. unfold Q.b3, Q.P, Q.p. rewrite <- EP.
    pose proof (lin3e69_easy.LpN_16 (2 * p + 3) ltac:(lia)).
    lia.
  - pose proof (lin3e105_model.token_exact ka i 2 ltac:(lia)) as T. cbv zeta in T.
    assert (A : 2 ^ pK ka = 8 * P4).
    { unfold pK. rewrite EP0. replace (Z.of_nat (2*p+3)) with (3 + 2 * Z.of_nat p) by lia.
      rewrite Z.pow_add_r, Z.pow_mul_r by lia. reflexivity. }
    assert (U : lin3e83_law.uK ka = 4 * (3 * a + 1)).
    { unfold lin3e83_law.uK. rewrite A4.
      replace (Z.of_nat ka) with (Z.succ (Z.of_nat (S m0))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
    assert (Y : 64 * Yq ka i 2 = Q.Yy X Fi).
    { rewrite Yq2 by lia. unfold cqK, Q.Yy, X. rewrite U. fold Fi. ring. }
    rewrite A, U in T. unfold Q.H0, Q.Bq, Q.P, Q.c0, Q.A. rewrite <- Y, <- EP. clear - T. lia.
Qed.
End Level.
