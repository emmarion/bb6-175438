(* Every child of an overflowed parent lives if the value with which it arrives is not too large. *)
(* Every child of an overflowed parent lives if its value Y at the parent satisfies 15 Y < 44 * 4^(P+1) and Y = 0 or 3 <= Y, for 12 <= P (leaves_child).
   The child touches the frozen word behind the parent like every other register (wake_frozen.wakes_frozen), which leaves the train of gaps 6 Lp P, ...,
     6 Lp 1, 6.
   It falls through this train by the same theorem as a merge (fall_train.fall_word), only with the tail tE: its price at the first gap is 6 * 4^(P+1) - 2 Y. *)
From Coq Require Import List Arith NArith ZArith Bool Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require child_cost visit_landing.
From L3 Require size_costs wake_frozen.
From L3 Require Import frozen_word.
From L3 Require Import fall_train word_value.
From L3 Require Import row_visit.
Import ListNotations.
Import fall_early register_state raw_register raw_table frozen_contact reading_table.
Import machine_rules sweep_tape register_round register_jump word_block child_behind_parent register_head size_costs frozen_word wake_frozen.
Local Open Scope Z_scope.
Ltac need K := match type of K with ?A -> _ => let h := fresh in assert (h : A); [|specialize (K h); clear h] end.

Lemma q4_lin h : (4 <= h)%nat -> 16 * (4 * Z.of_nat h + 11) <= p4 (S h).
Proof. induction 1 as [|h H IH]; [vm_compute; discriminate|]. rewrite fourS. lia. Qed.
Lemma room_child P : (1 <= P)%nat -> Z.of_nat (debc P) + U16 P + Z.of_nat (rl (Tp :: T1 :: fzr P)) = 8 * Z.of_nat (Lp P) + 4 * Z.of_nat P + 16.
Proof.
  intro HP. pose proof (word_value.Lp_ge5 P HP) as L5. rewrite (child_cost.room_sum P HP), LpN_eq, fzr_eq, (rl_regP [0%nat] _ eq_refl), blk_len. cbn [hc].
  assert (K : kapG 2 P = cellsW (blk P (Lp P - 2))) by exact (f_equal cellsW (top_blk 2 P)).
  rewrite K. lia.
Qed.
(* The blanks behind the train in which the child settles *)
Definition childFee P : nat := 24 * (2 * P + 3) + 40.
(* The way of the child on raw digits. It touches the frozen word behind the parent, which leaves the train of gaps 6 Lp P, ..., 6 Lp 1, 6
  in front of the word Short.
   The price at the first gap is 6 * 4^(P+1) - 2 Y. The child reads every marker, and the word Short turns its tail from tE to t1. *)
Lemma child_falls P Y : (12 <= P)%nat -> Y = 0 \/ 3 <= Y -> 15 * Y < 44 * p4 (S P) -> let F := childFee P in let L := (P + S P)%nat in
  let Z0 := afterValue P (6 * p4 (S P) - 2 * Y) in 16 * Z0 >= Z.of_nat F + 16 /\
  StepD true (KE, [], S P, Y) (fun r => fzB P ([S0]^^(N.to_nat (wakeNeed P P) + F) *> r)) (fun r => r) F (K1, [1%nat], (2 + L)%nat, 16 * (Z0 - 2 - p4 (S L)) + 16 - Z.of_nat F).
Proof.
  intros HP Y0 Y1 F L Z0. set (Y2 := 6 * p4 (S P) - 2 * Y). pose proof (four_pos P) as QP. pose proof (fourS P) as QS.
  pose proof (LpN_Z P) as Six. rewrite LpN_eq in Six. pose proof (q4_lin P ltac:(lia)) as Lin.
  assert (Ev : (2 | Y2)) by (exists (3 * p4 (S P) - Y); unfold Y2; ring).
  pose proof (long_ample P (S P) Y2 ltac:(lia) ltac:(lia) Ev ltac:(unfold Y2; lia)) as A.
  destruct A as (_ & _ & Low & _). change (afterValue P Y2) with Z0 in Low.
  assert (Fee : 16 * Z0 >= Z.of_nat F + 16).
  { pose proof (fall_price P Y2) as FP. change (afterValue P Y2) with Z0 in FP.
    assert (D : 1 <= 15 * Y2 - 8 * p4 P) by (unfold Y2; lia). pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 P) ltac:(lia) D) as D'.
    pose proof (q4_lin (P - 2) ltac:(lia)) as Q. replace (S (P - 2)) with (P - 1)%nat in Q by (clear - HP; lia). pose proof (fourS (P - 1)) as Q'.
    replace (S (P - 1)) with P in Q' by (clear - HP; lia). unfold F, childFee. clear - FP D' Q Q' HP. lia. }
  split; [exact Fee|]. destruct (bres_spec Y) as (d & Ed & Bd).
  assert (C : StepD true (KE, [], S P, Y) (fun r => fzB P ([S0]^^(N.to_nat (wakeNeed P P) + F) *> r)) (train Short P F) (6 * Lp P) (priced KE (S P) Y2)).
  { unfold priced.
    replace (Y2 - 2 - p4 (S (S P))) with (4 * (1 + Z.of_nat 0) * p4 (S P) - 2 * Y - 4 - Z.of_nat (6 * Lp P))
      by (rewrite (fourS (S P)); unfold Y2; lia).
    apply (wakes_frozen [] (S P) Y P F eq_refl); [lia..| |]; unfold whole; cbn [length need].
    - destruct (bres Y) as [|[|b]]; lia.
    - lia. }
  refine (step_join _ _ _ _ _ _ _ _ _ C _). pose proof (fall_train.fall_word KE P (S P) Y2 Short _ F ltac:(discriminate) Ev Low ltac:(lia) ltac:(lia) ltac:(unfold F, childFee; lia) eq_refl eq_refl ltac:(discriminate)) as E.
  fold L in E. change (afterValue P Y2) with Z0 in E. exact E.
Qed.
(* The law of the child. X leaves a word with the value V, g blanks in front of an overflowed parent. The child reads Y = V + 4 - g and lives as soon as Y is
   below 44/15 of 4^(P+1): behind the first gap its price leaves 8/15 of the train exactly under this bound. It leaves the gap, sweeps the parent, falls through
   the regular train and settles in the first childFee P cells behind it, a register of width 2P+3. It brings what the gap leaves
   over the fee of the parent and its own price, and its token. The gap must hold the cells in which it settles; an amount from 0 on always does. *)
Theorem leaves_child P V B X (g : N) : (12 <= P)%nat -> fall_early.leaves (S P) V B X -> 24 * Z.of_nat (S P) + 40 <= Z.of_N g ->
  let Y := V + 4 - Z.of_N g in let T := childToken P (V + 2 * Z.of_nat (S P) + B + 12) Y in Y = 0 \/ 3 <= Y -> 15 * Y < 44 * p4 (S P) ->
  0 <= childPrice P Y /\ 6 <= T /\
    forall G : nat, let M := (2 * P + 2)%nat in let r := Z.of_nat G - child_cost.parentFee P - childPrice P Y in
      0 <= r \/ 22 * Z.of_nat M + 52 <= Z.of_nat G - child_cost.parentFee P ->
      forall l R, exists c, X g l (register_cost.WOv (S P) *> [S0]^^G *> R) -[tm]->+ c /\ brings M r (Z.to_N T) l R c.
Proof.
  intros HP (_ & Leave) Hg Y T Y0 Y1. destruct (Leave g ltac:(lia)) as (x & n0 & gbc & R & _ & Units & Reach). fold Y in R, Units, Reach. set (F := childFee P).
  destruct (child_falls P Y HP Y0 Y1) as (Low & Fall). fold F in Low, Fall. set (Z0 := afterValue P (6 * p4 (S P) - 2 * Y)) in *.
  destruct (Fall x gbc R) as (y & H & i & Ry & Big & Run).
  pose proof (run_cells _ _ _ _ _ _ _ _ _ _ _ _ (register_cells.word_fzB P (N.to_nat (wakeNeed P P) + F)) register_cells.word_id (fun l r => progress_evstep _ _ _ (Run l n0 r))) as Cl.
  replace (2 + (P + S P))%nat with (2 * P + 3)%nat in * by (clear; lia).
  assert (EP : p4 (S (2 * P + 3)) = 16 * p4 (S (P + S P))) by (replace (2 * P + 3)%nat with (S (S (P + S P))) by (clear; lia); rewrite !(fourS (S _)); ring).
  set (V1 := 16 * Z0 - 16 - Z.of_nat F). replace (16 * (Z0 - 2 - p4 (S (P + S P))) + 16 - Z.of_nat F) with (V1 - p4 (S (2 * P + 3))) in * by (rewrite EP; unfold V1; ring).
  pose proof (fall_early.fall_price P (6 * p4 (S P) - 2 * Y)) as FV. fold Z0 in FV.
  pose proof (room_child P ltac:(lia)) as Rc. pose proof (wake_room P P ltac:(lia)) as Fz. rewrite fzcl_eq in Cl, Fz.
  set (f := V1 + Z.of_nat F - 2). assert (V0 : 0 <= V1) by (unfold V1; lia).
  assert (Ef : f = childPrice P Y).
  { pose proof (child_price P Y) as E. unfold f, FF in *. replace (P + 2)%nat with (S (S P)) in E by (clear; lia). rewrite !fourS in *. fold Y. clear - E FV. unfold V1 in *. lia. }
  assert (Et : T = V1 + Z.of_nat (i + n0 + clS (priced K1 (2 * P + 3) 0) y) + Z.of_N H - 8 * Z.of_nat P - 16).
  { unfold T, childToken. rewrite <- Ef. rewrite LpN_eq. cbn [Lp]. unfold f. clear - Cl Fz Units. unfold Y.
    change (clS (priced K1 (2 * P + 3) 0) y) with (clS (K1, [1%nat], (2 * P + 3)%nat, V1 - p4 (S (2 * P + 3))) y). lia. }
  rewrite Et, <- Ef. clearbody T. split; [|split].
  - unfold f, F, childFee. clear - V0. lia.
  - clear - V0 Big. unfold F, childFee in *. lia.
  - intros G M r Room l rr. pose proof (size_costs.priceOf_gen M 0) as P0.
    assert (Er : r = Z.of_nat G - (Z.of_nat (debc P) + U16 P - priceOf M 0) - f) by reflexivity. change (child_cost.parentFee P) with (Z.of_nat (debc P) + U16 P - priceOf M 0) in Room.
    set (gs := Z.of_nat G + 4 - Z.of_nat (debc P) - U16 P - Z.of_nat F).
    assert (Gs : 0 <= gs) by (assert (EM : Z.of_nat M = 2 * Z.of_nat P + 2) by (unfold M; clear; lia); unfold gs; clear - Room Er P0 V0 EM; unfold f, F, childFee in *; lia).
    exists (cfgS (priced K1 (S M) (priceOf M r)) y l (i + n0) ([S0]^^(N.to_nat (H + Z.to_N gs)) *> rr)). split.
    + eapply evstep_progress_trans; [exact (Reach l _)|]. replace (N.to_nat (H + Z.to_N gs)) with (N.to_nat H + Z.to_nat gs)%nat by (clear - Gs; lia). rewrite zeros_add.
      replace G with (N.to_nat (wakeNeed P P) + F + Z.to_nat gs)%nat by (unfold gs in *; clear - Gs Rc Fz; lia).
      rewrite (zeros_add (N.to_nat (wakeNeed P P) + F)), (frozen_block.wov_fzB P _ ltac:(lia)). exact (Run l n0 _).
    + assert (Pr : priceOf M r = V1 + 2 - gs) by (rewrite priceOf_sub, Er; unfold f, gs; ring). assert (EM : S M = (2 * P + 3)%nat) by (unfold M; clear; lia).
      exists (fun l R => cfgS (priced K1 (S M) (priceOf M r)) y l (i + n0) ([S0]^^(N.to_nat (H + Z.to_N gs)) *> R)). split; [|reflexivity]. exists y, (H + Z.to_N gs)%N, (i + n0)%nat. split; [|split; [|split; [|reflexivity]]].
      * rewrite Pr, EM. unfold priced, Rep in *. replace (V1 + 2 - gs - 2 - p4 (S (2 * P + 3)) + Z.of_N (H + Z.to_N gs)) with (V1 - p4 (S (2 * P + 3)) + Z.of_N H) by (rewrite N2Z.inj_add, Z2N.id by exact Gs; ring). exact Ry.
      * intros _. rewrite EM. clear - Big. unfold F, childFee in *. lia.
      * change (clS _ y) with (clS (priced K1 (2 * P + 3) 0) y). rewrite Pr, Z2N.id by (clear - V0 Big; unfold F, childFee in *; lia). unfold M. clear - Gs. lia.
Qed.
