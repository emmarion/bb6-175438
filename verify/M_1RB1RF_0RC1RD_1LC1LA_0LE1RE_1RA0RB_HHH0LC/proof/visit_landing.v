(* A register takes a marker in front of a wide gap (crossing), whatever its digits and the parity of its price Y. An odd price stays 8 below the top of the range.
   A fresh register of P letters has the price AP P + 2 - r in front of the gap r. So it lands at every odd r from 6 to AP P + 1 (meet). No digit of r is read.
   The marker acts on two numbers only, the price and the token of the register (contact). *)
From L3 Require raw_table reading_table register_cost train_left fall_early tape_walk fall_free size_costs price_register sweep_round register_climb word_top.
From L3 Require Import row_visit frozen_word digit_repair.
From L3 Require Import fall_train digit_sum word_cell_count contact_word word_value.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
Import ListNotations.
Import register_state raw_register raw_table machine_rules sweep_tape sweep_round register_round register_jump tape_walk word_block word_value(Ew, edg) price_register register_head register_climb train_left child_behind_parent.
Local Open Scope Z_scope.

(* THE CROSSING. A register of M pairs of digits and price Y meets a marker in front of the gap H, whatever its digits and the parity of Y: the marker is one row of
   the table of readings. An odd price gives 24 more, and it must stay 8 below the top of the range. *)
Theorem crossing M H Y : (1 <= M)%nat -> 0 < Y -> (Z.odd Y = true -> Y <= 8 * p4 M - 8) -> 6 <= Z.of_N H ->
  StepD false (priced K1 M Y) (fun r => mk6 *> [S0]^^(N.to_nat H) *> r) (fun r => r) (N.to_nat H) (priced K1 (S M) (4 * Y - 2 + (if Z.odd Y then 24 else 0) - Z.of_N H)).
Proof.
  intros M1 Y0 Top HH. unfold priced. set (I := Y - 2 - p4 (S M)). destruct (bres_spec I) as (u & E & B). pose proof (fourS M) as P7. pose proof (fourS (S M)) as P8. pose proof (p4_eq M) as P6.
  replace (4 * Y - 2 + (if Z.odd Y then 24 else 0) - Z.of_N H - 2 - p4 (S (S M))) with (4 * I + (if Z.odd Y then 28 else 4) - Z.of_nat (N.to_nat H)) by (unfold I; destruct (Z.odd Y); lia).
  assert (Od : if Z.odd Y then (bres I = 1 \/ bres I = 3)%nat else (bres I = 0 \/ bres I = 2)%nat).
  { destruct (Z.odd Y) eqn:O; [apply Z.odd_spec in O as [j J]|rewrite <- Z.negb_even in O; apply Bool.negb_false_iff, Z.even_spec in O as [j J]]; unfold I in *; lia. }
  assert (T : reading_table.reads K1 Mark (bres I) = Some (reading_table.Row K1 false 1 (if Z.odd Y then 28 else 4)) /\ reading_table.least K1 Mark (bres I) <= Y - 2 + Z.of_nat (bres I))
    by (destruct (Z.odd Y); destruct Od as [O|O]; rewrite O in *; (split; [reflexivity|]); cbn [reading_table.least]; unfold I in *; lia).
  destruct T as (T & Lo). pose proof (reading_table.asks K1 Mark (bres I) ltac:(lia)).
  apply (raw_table.read_raw K1 [1%nat] M I Mark (N.to_nat H) _ T eq_refl M1 ltac:(discriminate)); unfold whole, I in *; cbn [reading_table.plus length]; [lia..|].
  destruct (Z.odd Y); [intros _; specialize (Top eq_refl)|discriminate]. lia.
Qed.
Import row_gaps row_visit size_costs.
(* A fresh register of P letters lands at every odd gap r that its price reaches. *)
Definition Lands P (r : Z) := 6 <= r /\ r mod 2 = 1 /\ r <= AP P + 1.
Lemma Tthr_range P : 2 * Z.of_nat P + 2 <= Tthr P <= 5 * Z.of_nat P + 2.
Proof. unfold Tthr, k1. rewrite word_top.kapZ_eq. unfold kapG. pose proof (word_bounds.cellsW_le (blkN P (LpN P - 1))) as Q. rewrite blkN_length in Q. lia. Qed.
(* Blanks behind its gap belong to the gap, and the price is as much lower. *)
Lemma fresh_zeros P Y l n R : Y <= AP P + 2 -> freshReg P Y l ([S0]^^n *> R) = freshReg P (Y - Z.of_nat n) l R.
Proof. intro H. unfold freshReg. rewrite <- zeros_add. do 4 f_equal. lia. Qed.
(* The price is positive, the gap H behind the marker has room for the letters of the new register, and an odd price stays below the top of its range. *)
Definition fits P Y H := 0 < Y /\ 8 * Z.of_nat P + 21 <= H /\ (Z.odd Y = true -> Y <= 8 * p4 P - 8).
(* THE CONTACT. A register takes the marker in front of the gap H, whatever its digits are. It gains a letter, and its new price and its new token follow from the
   old ones, from H and from the parity of the price. *)
Theorem contact {M Y X C} (H : N) : let P := S M in let d := if Z.odd Y then 24 else 0 in fits P Y (Z.of_N H) -> stands M Y X C ->
  exists C', stands P (4 * Y - 2 + d - Z.of_N H) (X + 3 * Y + d) C' /\ forall l R, C l (trailR [H] R) -[tm]->* C' l R.
Proof.
  intros P d (He & HH & Top) (x & G & n & R & _ & Cn & At). fold P in R, Cn, At.
  destruct (crossing P H Y ltac:(unfold P; lia) He Top ltac:(lia) x G R) as (y & G' & i & Ry & Big & Run). fold d in Ry, Run.
  exists (fun l R => cfgS (priced K1 (S P) (4 * Y - 2 + d - Z.of_N H)) y l (i + n) ([S0]^^(N.to_nat G') *> R)). split; [|intros l r; rewrite At; exact (Run l n r)].
  exists y, G', (i + n)%nat. split; [exact Ry|]. split; [intros _; lia|]. split; [|reflexivity].
  pose proof (run_cells _ _ _ _ _ _ _ _ _ _ _ _ (register_cells.word_mark (N.to_nat H)) register_cells.word_id (fun l r => Run l n r)) as Q.
  clear - Q Cn HH. lia.
Qed.
(* A register that has met the marker in front of the gap H at the price x. *)
Definition contactOver P (H : N) x := stands P (4 * (AP P + 2 - x) + 22 - Z.of_N H) (KR P + 6 - 3 * x).
(* A register that brings an amount r at which it lands falls to the fresh one of size P and takes the marker in front of the gap H.
   The gap has to hold six words of this size, as every gap of a row does. *)
Theorem meet {P H r X l R c} : (2 <= P)%nat -> Lands P r -> (6 * LpN P <= H)%N -> brings P r X l (trailR [H] R) c ->
  exists C, contactOver P H r C /\ c -[tm]->* C (ls l (btoks [X])) R.
Proof.
  intros HP (R6 & Od & Rm) HH B. destruct P as [|M]; [lia|]. pose proof (brings_fresh (P := S M) (r := r) ltac:(lia) ltac:(lia) B) as First. pose proof (Lp_pos (S M)) as L5.
  pose proof (size_level.LpN_lin M) as Six. rewrite LpN_S in HH. set (Y := AP (S M) + 2 - r) in *.
  pose proof (row_visit.AP_top (S M)) as Top. pose proof (AP_four (S M) ltac:(lia)) as A4.
  assert (Oy : Z.odd Y = true) by (apply Z.odd_spec; exists ((AP (S M) + 1 - r) / 2); unfold Y; lia).
  destruct (contact H (M := M) (Y := Y) ltac:(split; [unfold Y; lia|]; split; [lia|]; intros _; rewrite register_size.fourS in Top; unfold Y; lia) (fresh_stands M Y ltac:(unfold Y; lia))) as (C & W & Run). rewrite Oy in W.
  exists C. split; [|exact (evstep_trans _ _ _ _ First (Run _ _))]. unfold contactOver, KR. fold Y.
  replace (4 * Y + 22 - Z.of_N H) with (4 * Y - 2 + 24 - Z.of_N H) by lia.
  match type of W with stands _ _ ?t _ => replace (3 * AP (S M) + 6 * Z.of_N (LpN (S M)) + 26 + 6 - 3 * r) with t by (unfold Y; lia) end. exact W.
Qed.
(* It brings the next amount and the next token. *)
Lemma contact_brings {P H x C} l R : contactOver P H x C -> brings P (Z.of_N H - 4 + 4 * x - KR P) (Z.to_N (KR P + 6 - 3 * x)) l R (C l R).
Proof.
  intro W. pose proof (stands_brings l R W) as B. replace (Z.of_N H - 4 + 4 * x - KR P) with (priceOf P (4 * (AP P + 2 - x) + 22 - Z.of_N H)); [exact B|].
  unfold KR, priceOf. lia.
Qed.

Import fall_early.
Local Open Scope Z_scope.
(* A fresh register falls through a train that its price fills. *)
Lemma fresh_fall n M Y : ample n M Y -> Y <= AP M + 2 -> leaves (M + n + 3) (exitV n M Y) (6 * Z.of_N (LpN M) - Y - 2 * Z.of_nat M - 6 * Z.of_nat n - 6 + Z.of_nat (register_cells.trainMass n))
  (fun g l rr => freshReg M Y l (train_left.train train_left.Long n (N.to_nat g) rr)).
Proof.
  intros A Up. pose proof (proj1 (proj2 A)) as M1. destruct M as [|P]; [lia|]. pose proof (row_visit.AP_top (S P)) as Top.
  refine (leaves_from _ _ _ _ _ _ _ (long_fall n P Y _ _ A ltac:(lia) (fresh_stands P Y Up)) eq_refl _ (fun g l rr => evstep_refl _ _)). lia.
Qed.
(* The units of the word that the price x leaves behind a train, linear in x like its value. *)
Definition mergeUnits P x := (128 * p4 P + 1) * x + OGc P - mergeValue P x - 2 * Z.of_nat (PEof P) - 10.
(* The register at a contact C falls through the train behind it and leaves the word of the price x. *)
Definition merges P x (C : side -> side -> Q * tape) := leaves (PEof P) (mergeValue P x) (mergeUnits P x) (fun g l rr =>
  C l (train_left.train train_left.Long P (N.to_nat g) rr)).
(* Behind the labels Bs a register with room for its whole life leaves its token and its frozen word. *)
Lemma leaves_walk PE V B X (g f : N) : leaves PE V B X -> (Z.of_N g = V + spill PE + Z.of_N f)%Z ->
  5 <= V + 2 * Z.of_nat PE + B + 12 /\ forall l Bs R, X g (ls l (btoks Bs)) R -[tm]->+
    walkS l Bs (Z.to_N (V + 2 * Z.of_nat PE + B + 12)) (register_cost.WOv PE *> [S0]^^(N.to_nat f) *> R).
Proof.
  intros Lv E. destruct (leaves_ovf _ _ _ _ g (N.to_nat f) Lv ltac:(lia)) as (k & U & Run). split; [lia|]. intros l Bs R.
  rewrite (walkS_chr _ _ _ _ (3 + k)) by lia. exact (Run l _ _).
Qed.
