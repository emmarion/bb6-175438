(* The numbers that decide between fold and child: the gaps at the end of the list, the blanks of the frozen word and the value that reads them. *)
From L3 Require register_late list_read counter_even_word counter_last_visit token_formula token_window.
From L3 Require Import frozen_word counter_level register_size.
From Coq Require Import Lia.
Import register_late counter_level_numbers size_level.
From Coq Require Import ZArith.
Import counter_even_word counter_visit_gap list_read counter_level token_formula.
Import frozen_word.
Local Open Scope Z_scope.
(* The gap in front of the child, the gap behind it, and the value that the register of the stop has when the train of the frozen word is read. *)
Definition gOf (ka : nat) : Z := tok1 ka (listEnd ka - 2) - 2 * GK ka (listEnd ka) - 9 * Z.of_nat (P0K ka) - 27.
Definition hOf (ka : nat) : Z := tokJ ka (listEnd ka - 2) 2 - 2.
(* The value of the register of the stop when it has woken the frozen word and read its train. *)
Definition stopV (m0 : nat) : Z :=
  16 * frozen_word.contact_child_words.absI (4 * counter_last_visit.stopY m0 + 6 * GK (m0 + 2) (listEnd (m0 + 2)) + 36 * Z.of_nat (lp m0) + 118 - 2 * p4 (2 * lp m0 + 4)) (train_left.dtsN (2 * lp m0 + 3)) + 16.
(* All of them are polynomials in P = 4 ^ p, in a, and in w, which is fifteen times the price of a visit at the last gap but two, less its constant.
   The parity of the level enters by the ratio of w and P, and by terms of low degree in the size of the stop. *)
Section Level.
Variables (m0 : nat).
Hypothesis Hm : (1 <= m0)%nat.
Notation ka := (m0 + 2)%nat.
Notation p := (lp m0).
Notation a := (aL m0).
Notation P := (p4 (lp m0)).
Notation i := (listEnd (m0 + 2) - 2)%nat.
Notation w := (growth m0 (listEnd (m0 + 2) - 2)).
Notation b := (Nat.even m0).
Lemma share_num : let C := if b then 16384 else 65536 in C * w = 120 * P + 87 * levK m0 /\ C * (3 * a + 1) <= P.
Proof using Hm.
  pose proof (counter_level_stop.kOf_par m0) as Kp. pose proof (list_end m0 Hm) as LE. pose proof (list_read.list_long ka ltac:(lia)) as LL. pose proof (lev_am m0) as Am. cbv zeta.
  replace (if b then 16384 else 65536) with (p4 (if b then 7 else 8)) by (destruct b; reflexivity). split; [apply growth_size; destruct b; lia|].
  rewrite <- (levK_P m0), Z.mul_comm. apply Z.mul_le_mono_nonneg_l; [lia|]. apply compare_p4; destruct b; lia.
Qed.
Lemma stop_num : let c := if b then 4 else 1 in
  15 * counter_last_visit.stopY m0 = 61440 * (P * P) + (480 + 90 * c * (c - 1)) * P - 16384 * w * (480 * P + 3 * c) - (960 * a + 312) * (120 * (c - 1) * P + 3 * c - 5).
Proof using Hm.
  cbv zeta. pose proof (counter_last_visit.stop_val m0 Hm) as Y. pose proof (visitY_15 m0 (lastJ m0)) as YJ. fold (lastY m0) in YJ.
  pose proof (list_end m0 Hm) as LE. pose proof (list_read.list_long ka ltac:(lia)) as LL. replace (lastJ m0) with (S (S (S i))) in YJ by (unfold lastJ; destruct b; lia).
  rewrite !growth_S in YJ. assert (PY : P * (15 * lastY m0) = P * _) by (rewrite YJ; reflexivity). cbv zeta in Y. unfold landY in Y. destruct b; lia.
Qed.
Theorem prices : let R := 160 * P + 1 in let c := if b then 4 else 1 in
  75 * gOf ka = 115343360 * (P * P * P * P) - 30720 * (P * P) * (116 * w * R + 160 * P + 640 * a + 208)
    + 51200 * (P * P) - 29580 * w * R - 4800 * P - 39900 * a - 12925 /\
  3 * Z.of_N (usualNeed (P0K ka) (P0K ka)) = 2048 * (P * P) - 828 * a - 248 /\
  15 * stopV m0 = 1024 * (P * P) * (60 * counter_last_visit.stopY m0 + 18432 * w * R - 7680 * (P * P) - 2880 * P - 11520 * a - 3774)
    - 524288 * (P * P * P * P) + 30720 * (P * P) - 112 /\
  320 * hOf ka = 671088640 * (P * P * P * P) + 61440 * P - 5 * (1479 * w) * (983040 * (P * P * P) + 6144 * (P * P) - 32 * P) + 1479 * w + 245760 * a + 87872.
Proof using Hm.
  cbv zeta. pose proof (P0K_real m0 Hm) as EP0. pose proof (lev_pa m0) as Pa. pose proof (list_read.list_long ka ltac:(lia)) as LL.
  assert (Ga : 5 * GK ka i = 4 * w * (160 * P + 1) - 160 * P - 2020 * a - 668) by (rewrite (GK_val m0 Hm); ring).
  assert (Gb : 5 * GK ka (listEnd ka) = 1024 * w * (160 * P + 1) - 160 * P - 2020 * a - 668).
  { rewrite (GK_val m0 Hm). replace (growth m0 (listEnd ka)) with (256 * w) by (replace (listEnd ka) with (S (S i)) at 2 by lia; rewrite !growth_S; ring). ring. }
  unfold gOf, hOf, stopV. split; [|split; [|split]].
  - pose proof (tok1_15 ka i) as ET. cbv zeta in ET. rewrite (list_read.FF_pK ka) in ET. unfold price_at, size_costs.dK in ET. rewrite (A_real m0 Hm), (uK_real m0 Hm) in ET. unfold pK in ET. rewrite EP0 in ET.
    assert (PG : P * P * (5 * GK ka i) = P * P * _) by (rewrite Ga; reflexivity). rewrite EP0. lia.
  - unfold usualNeed. rewrite EP0. pose proof (register_size.LpN_Z (2 * p + 3)) as EL. replace (S (2 * p + 3)) with (2 * p + 4)%nat in EL by lia.
    rewrite double_power in EL. change (p4 4) with 256 in EL. pose proof (counter_level.LpN_16 (2 * p + 3) ltac:(lia)). lia.
  - rewrite Z.mul_add_distr_l, Z.mul_shuffle3, absI_train, !double_power. change (p4 3) with 64. change (p4 4) with 256.
    assert (PG : P * P * (5 * GK ka (listEnd ka)) = P * P * _) by (rewrite Gb; reflexivity). lia.
  - pose proof (token_window.token_exact ka i 2 ltac:(lia) ltac:(lia)) as T. unfold unitK in T. cbv zeta in T.
    assert (Y : 64 * Yq ka i 2 = 1479 * w) by (rewrite Yq2 by lia; unfold cqK, growth; rewrite (uK_real m0 Hm); ring).
    rewrite (A_real m0 Hm), (uK_real m0 Hm) in T. rewrite <- Y. clear - T. lia.
Qed.
End Level.
