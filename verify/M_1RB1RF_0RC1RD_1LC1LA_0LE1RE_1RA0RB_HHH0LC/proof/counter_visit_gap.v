(* The gaps of the list of an early level, and that a visit leaves the other blanks untouched. *)
From L3 Require register_late list_read counter_visit.
From L3 Require Import counter_level register_size.
From Coq Require Import Lia.
Import register_jump word_block register_late counter_level_numbers size_level.
From Coq Require Import ZArith.
Import counter_level counter_visit counter_level_stop list_read.
Local Open Scope Z_scope.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat).
Hypothesis Hm : (1 <= m0)%nat.
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation k := (kOf m0).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (p4 (lp m0)).
Lemma P0K_real : P0K (m0 + 2) = (2 * p + 3)%nat.
Proof.
  pose proof (lev_pa m0) as Pa. unfold P0K, lK. replace (m0 + 2 - 1)%nat with (S m0) by lia.
  rewrite LpN_S. pose proof (LpN_eq m0) as EL. unfold aL in Pa. lia.
Qed.
Lemma lK_real : Z.of_N (lK (m0 + 2)) = 4 * a + 1.
Proof. unfold lK. replace (m0 + 2 - 1)%nat with (S m0) by lia. rewrite LpN_S. pose proof (LpN_eq m0) as EL. unfold aL. lia. Qed.
Lemma A_real : 2 ^ pK (m0 + 2) = 8 * P4.
Proof. unfold pK. rewrite P0K_real. replace (Z.of_nat (2 * p + 3)) with (3 + 2 * Z.of_nat p) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by lia. reflexivity. Qed.
Lemma uK_real : p4 (m0 + 2) = 12 * a + 4.
Proof. rewrite (uK_l (m0 + 2)), lK_real by lia. lia. Qed.
Theorem GK_val j : 5 * GK (m0 + 2) j = 640 * (P4 * growth m0 j) + 4 * growth m0 j - 160 * P4 - 2020 * a - 668.
Proof. pose proof (GK_form (m0 + 2) ltac:(lia) j) as G. unfold cqK in G. rewrite lK_real, A_real, uK_real in G. unfold growth. lia. Qed.
(* A gap that is d places before the last one is smaller by 16 ^ d. *)
Lemma GK_room j d : (j + d <= listEnd (m0 + 2))%nat -> 16 ^ Z.of_nat d * GK (m0 + 2) j <= 256 * (P4 * P4).
Proof. intro J. apply (fits_iff (m0 + 2) _ ltac:(lia)) in J. pose proof (list_read.GK_room (m0 + 2) j d ltac:(lia) J) as R. rewrite A_real in R. lia. Qed.
Lemma list_fits j : (j <= listEnd (m0 + 2) <-> 2 * j + m0 + 4 <= p)%nat.
Proof. rewrite <- (list_read.fits_iff (m0 + 2) _ ltac:(lia)). unfold list_read.fits, PbK. rewrite P0K_real. lia. Qed.
(* THE GAP OF A VISIT. Of the visitFb blanks that a return leaves in front of the next visit, that visit reads visitU (S j).
   The others stand on the tape as a gap of the list. *)
Theorem visit_free j : (j <= listEnd (m0 + 2))%nat -> Z.to_N (visitFb m0 j) = (visitU m0 (S j) + N.of_nat (4 + Z.to_nat (GK kap j)))%N.
Proof.
  intro J. apply list_fits in J. pose proof (visit_pos m0 Hm (S j) ltac:(lia)).
  pose proof (visit_drop m0 j) as D. pose proof (visitY_15 m0 j) as X. pose proof (visitY_S m0 j) as XS.
  pose proof (GK_val j). pose proof (GK_low kap ltac:(lia) j). pose proof (P4_L m0). pose proof (lev_pa m0).
  unfold visitU, visitFb in *. lia.
Qed.
(* The old list has one gap more on an odd level: the reentry reads that one itself. *)
Theorem list_end : listEnd (m0 + 2) = if Nat.even m0 then k else (k - 1)%nat.
Proof.
  pose proof (kOf_par m0) as K. pose proof (list_read.strip_length (m0 + 2) ltac:(lia)) as E. rewrite P0K_real in E.
  replace (Nat.even (m0 + 2)) with (Nat.even m0) in E by (rewrite Nat.add_comm; reflexivity).
  destruct (Nat.even m0); lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
