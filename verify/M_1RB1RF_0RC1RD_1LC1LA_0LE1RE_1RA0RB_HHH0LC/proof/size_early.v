(* Formulas of the register sizes and costs on the early levels. *)
From BusyCoq Require Import Individual62.
From Coq Require Import ZArith Lia.
From L3 Require machine_rules one_marker register_climb register_jump register_late register_marker_climb register_round size_costs size_level
 word_block word_cell_count word_top.
From L3 Require Import row_visit row_gaps register_size.

Module register_cost_z.
Import register_jump size_level word_block word_cell_count register_climb size_costs register_late.
Local Open Scope Z_scope.
Local Close Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
(* THE CONSTANTS OF A WIDTH. Every number of a width comes from its length L and the digit sums of its top words;
   on the widths of the levels these sums are the width itself. *)
Export word_cell_count(k1, Tthr) size_costs(LN_).
Local Open Scope Z_scope.
Lemma LN_S n : LN_ (S n) = 4 * LN_ n + 1.
Proof. unfold LN_. rewrite LpN_S. lia. Qed.
Lemma width_sums m : let p := lp m in kapG 1 (S p) = N.of_nat p /\ kapG 3 p = N.of_nat p.
Proof.
  intro p. pose proof (lp_pk m) as E. fold p in E. cbn [pk] in E. destruct (Nat.eq_dec m 0) as [->|M]; [vm_compute; split; reflexivity|].
  pose proof (LpN_eq m) as EL. pose proof (steady_P m (S p) ltac:(lia) ltac:(lia)) as N. pose proof (N (S p) 1%N). pose proof (N p 3%N). lia.
Qed.
Theorem widths m : let p := lp m in let a := aL m in let Q := pk (S m) in
  Tthr Q = 138 * a + 40 /\ AP p = 6 * LN_ p - 138 * a - 44 /\ 400 * a + 226 <= AP Q + 2.
Proof.
  intros p a Q. pose proof (lp_pk m : S p = Q) as E. destruct (width_sums m) as [A B]. fold p in A, B. assert (EQ : Z.of_nat Q = 46 * a + 13) by (unfold Q, pk, a, aL; lia).
  assert (K1 : k1 Q = 46 * a + 12) by (unfold k1; rewrite word_top.kapZ_eq; fold Q in E; rewrite <- E, A; lia).
  pose proof (kapG_le 3 Q) as H3. pose proof (LpN_lin Q) as HL.
  unfold Tthr, AP, LN_. rewrite K1, B. fold a. repeat split; lia.
Qed.
End register_cost_z.

Module contact_tail_b.
Import register_jump size_level machine_rules register_round register_climb register_marker_climb register_late register_cost_z row_visit row_gaps.
Local Open Scope Z_scope.
Definition tokB1 (m : nat) : N := Z.to_N (tokB1Z m - 2).
Lemma tokB1_val m : Z.of_N (tokB1 m) = tokB1Z m - 2 /\ (32 * pk (S m) + 30 <= N.to_nat (tokB1 m))%nat.
Proof.
  pose proof (pk_ge (S m)) as G. pose proof (one_marker.Lp_wide (pk (S m)) ltac:(lia)) as W.
  pose proof (LpN_eq (pk (S m))). unfold tokB1, tokB1Z, aL. cbn [pk] in *. lia.
Qed.
Theorem tailB_run {m X C} (H : nat) : let p := lp m in Z.of_nat H = 6 * LN_ (S p) + 1200 * aL m + 678 ->
  2 <= X -> raw_register.stands p (- 80 * aL m - 50) X C -> forall l R,
  C l (trailR [N.of_nat H] R) -[tm]->+ freshReg p (6 * LN_ p - 1520 * aL m - 876) (register_view.pushMark (register_view.pushMark l (Z.to_N (X - 2))) (tokB1 m)) R.
Proof.
  intros p HH X2 St l R. pose proof (lp_pk m : S p = _) as EQ. destruct (widths m) as (Tp & Kp & _). fold p in Tp, Kp. clearbody p. pose proof (pk_ge (S m)) as Hpk. rewrite <- EQ in Hpk. pose proof (one_marker.Lp_wide (S p) ltac:(lia)) as Wd. pose proof (Lp_Z (S p)) as LZ.
  assert (exists b, Lp m = 4 * b + 1)%nat as [b Eb] by (destruct m as [|q]; [exists 0%nat|exists (Lp q)]; reflexivity).
  assert (EP : S p = (46 * Lp m + 13)%nat) by (rewrite EQ; reflexivity).
  pose proof (tokB1_val m) as [ET _]. unfold tokB1Z in ET. rewrite <- EQ in *.
  fold (LN_ (S p)) in ET.
  unfold aL in *.
  pose proof (one_marker.lost_size (p := p) (Y := - 80 * Z.of_nat (Lp m) - 50) (X := X) (C := C) H) as O. cbv zeta in O.
  replace (4 * (- 80 * Z.of_nat (Lp m) - 50) + 6 * LN_ (S p) - Z.of_nat H + 6 * LN_ p + 2) with (6 * LN_ p - 1520 * Z.of_nat (Lp m) - 876) in O by lia.
  specialize (O ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold LN_ in HH; lia) ltac:(lia) St l R).
  unfold register_view.pushMark at 2. replace (2 + N.to_nat (Z.to_N (X - 2)))%nat with (Z.to_nat X) by lia. replace (tokB1 m) with (one_marker.mark (S p) (- 80 * Z.of_nat (Lp m) - 50)); [exact O|]. unfold tokB1, tokB1Z, aL. rewrite <- EQ. unfold one_marker.mark, LN_ in *. rewrite LpN_eq in *. lia.
Qed.
End contact_tail_b.
