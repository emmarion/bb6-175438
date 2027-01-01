(* Every early level in one theorem for both parities, by induction from the evaluated table of level number 1 (counter_step_price.st3). *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool List NArith ZArith Lia.
From L3 Require child_behind_parent counter_even_word counter_stop counter_visit fall_early_value register_climb register_jump register_late
 size_costs start_number.
From L3 Require Import counter_level counter_pass counter_step counter_table frozen_word register_size.

Module counter_levels.
Import fall_early_value child_behind_parent counter_table counter_level counter_level_stop counter_pass counter_cycle register_late
 counter_level_numbers counter_pass_even counter_seed counter_stop counter_step counter_even_word counter_step_price.
Local Open Scope Z_scope.
(* THE LEVEL. The parity of its number chooses the register of the stop (stopM, stopQ, stopP), and at an even level it puts
   two tokens in front of the list. Nothing else about the step depends on it. *)
Section Level.
Variables (m0 : nat).
Hypothesis Hm : (1 <= m0)%nat.
Local Notation b := (Nat.even m0).
Local Notation F := (FF (2 * lp m0 + 4)).
Theorem level_stop : counter_fall.crosses (stopQ b m0) (stopM b m0) (stopP b m0) /\ 100000 * (aL m0 + 1) <= F /\
  landY m0 + 48 * Z.of_nat (lp m0) + 160 <= fall_early.exitV (stopQ b m0) (stopM b m0) (stopP b m0) /\ landY m0 <= stopA b m0 <= 2 * F /\ (b = true -> 4 * stopA b m0 <= F).
Proof using Hm.
  pose proof (counter_step_price.FF_P4 (lp m0)) as FQ. pose proof (lev_pa m0) as Pa.
  pose proof (stop_next m0 Hm) as EP. pose proof (last_price m0) as LP. destruct (last_size m0 Hm) as (EA & E1 & EE & A5 & AP & P6). destruct (last_num m0) as (EQ & R & EM). destruct (last_turn m0 Hm) as [TV TA].
  split.
  - pose proof (size_costs.room_bounds (stopM b m0)) as [U _].
    pose proof (register_size.LpN_Z (stopM b m0)) as LM. fold (LN_ (stopM b m0)) in LM. clear TV TA FQ.
    assert (Ev : Z.even (stopP b m0) = true) by (rewrite EP; unfold nextP, landY; apply Z.even_spec; eexists (2 * lastP m0 - 12 * p4 (stopM b m0) - 120 * aL m0 - 39); ring).
    unfold counter_fall.crosses. rewrite Ev, <- EQ, EP. unfold nextP, landY. rewrite fourS, EM in *.
    destruct b; cbn [stopM stopQ] in *; repeat split; lia.
  - pose proof (last_range m0 Hm) as V. pose proof (last_count m0 Hm) as C. clear EP LP EA EE EM EQ.
    assert (X : 0 <= p4 (lastQ m0) * (landY m0 - 2) <= p4 (lp m0) * p4 (lp m0))
      by (clear V C FQ; unfold landY; split; [apply Z.mul_nonneg_nonneg|apply Z.mul_le_mono_nonneg]; destruct b; lia).
    unfold landY in *. clear R. destruct b; repeat split; lia.
Qed.
Theorem level_time : counter_step_price.price_range F (levelTime m0).
Proof using Hm.
  destruct level_stop as (_ & _ & _ & A & _). pose proof (lev_pa m0) as Pa. pose proof (lev_am m0) as Am.
  pose proof (counter_step_price.FF_P4 (lp m0)) as FQ. destruct (last_size m0 Hm) as (_ & _ & _ & _ & A0 & _).
  pose proof (proj2 (last_range m0 Hm)) as P2.
  pose proof (child_behind_parent.FF_LpN (2 * lp m0 + 4)) as L. unfold stepTime, child_behind_parent.childToken, landY in *.
  match goal with |- context [child_behind_parent.childPrice ?P ?y] => replace y with (80 * aL m0 + 26) by lia end.
  rewrite <- !Z.add_assoc, <- Z.add_opp_r, <- !Z.add_assoc. apply counter_step_price.table_price; lia.
Qed.
Variables (TA TB : list N).
Hypothesis St : lvSt m0 TA TB.
Theorem level_turns : turnsAt (stopM b m0) (stopQ b m0) (stepTail b m0 TA) (stopP b m0) (landY m0).
Proof using Hm St.
  pose proof (lp_pos m0) as Hp. pose proof (kOf_ge2 m0) as H2.
  pose proof (trips (lp m0) Hp _ _ _ _ (kOf m0) St (kOf_trips m0)) as W.
  unfold Pair in W. replace (firstRow _ _ _ (kOf m0)) with 0 in W by (destruct (kOf m0); [lia|reflexivity]). change (price _ _) with (visitY m0) in W.
  destruct b eqn:E; cbn [stopM stopQ stepTail]; [|exact (pair_turns _ _ _ _ _ _ Hp W)].
  pose proof (lev_pa m0) as Pa. destruct (counter_visit.base_room m0 Hm) as [_ A5]. pose proof (shift_ok m0 Hm E) as Sh. unfold lastY, lastJ in Sh. rewrite E in Sh.
  pose proof (pair_turns _ (lp m0 - 1) _ _ _ _ ltac:(lia)
    (pair_shift (S (lp m0)) (lp m0) _ _ _ _ 0 ltac:(lia) ltac:(lia) ltac:(lia) Sh W)) as R.
  replace (S (lp m0 - 1)) with (lp m0) in R by lia. exact R.
Qed.
(* A table column of the level. The input has to pay for the row of the overflow and for three quarters of F. *)
Theorem level_prefix x : 4 * stopA b m0 + 3 * F <= 4 * x -> prefixAt (S m0) (levelTail m0 TA) (levelTime m0) x.
Proof using Hm St.
  intro Low. destruct level_stop as (C & Big & V & A & _). pose proof (lev_am m0) as Am. pose proof (lev_pa m0) as Pa.
  assert (Y0 : 28 <= landY m0) by (unfold landY; lia).
  pose proof (prefix_law (lp m0) _ _ _ _ (landY m0) x (stop_width b m0) C level_turns ltac:(unfold stopA in A; lia) ltac:(lia) V
    (child_value m0)) as H.
  unfold prefixAt. rewrite lp_S, readY_S, Z.add_sub_assoc.
  apply H. fold (stopA b m0). unfold landY. clear - Low Big Pa. lia.
Qed.
(* At an even level three quarters of F pay more than the row of the overflow. *)
Lemma level_short x : b = true -> F <= x -> prefixAt (S m0) (levelTail m0 TA) (levelTime m0) x.
Proof using Hm St. intros E X. destruct level_stop as (_ & _ & _ & _ & Short). specialize (Short E). apply level_prefix. lia. Qed.
Lemma level_long x : F * F <= x -> prefixAt (S m0) (levelTail m0 TA) (levelTime m0) x.
Proof using Hm St.
  intro X. destruct level_stop as (_ & Big & _ & A & _). pose proof (lev_am m0) as Am.
  assert (100000 * F <= F * F) by (apply Z.mul_le_mono_nonneg_r; lia). apply level_prefix. lia.
Qed.
End Level.
(* The levels after the one that Coq has run: level S n has the tail and the time that level n leaves. *)
Definition seqT (n : nat) : Z := match n with O => time3 | S _ => levelTime n end.
Fixpoint seqK (n : nat) : list N := match n with O => tail3 | S j => levelTail n (tokensA n (seqK j) (seqT j)) end.
Definition seqA (n : nat) : list N := tokensA (S n) (seqK n) (seqT n).
Definition seqB (n : nat) : list N := tokensB (S n) (seqK n) (seqT n).
Lemma n_ev n : Nat.odd n = true -> (2 <= S n)%nat /\ Nat.even (S n) = true.
Proof. intro H. split; [destruct n; [discriminate | lia]|]. rewrite Nat.even_succ. exact H. Qed.
Lemma even_S n : Nat.even n = false -> Nat.even (S n) = true /\ (2 <= S n)%nat.
Proof.
  intro H. destruct (n_ev n (proj2 (negb_true_iff _) H)) as [A B]. exact (conj B A).
Qed.
Theorem seq_runs n : lvSt (S n) (seqA n) (seqB n).
Proof.
  induction n as [|n R]; [exact st3|]. assert (Hm : (1 <= S n)%nat) by lia. destruct (level_time (S n) Hm) as [T _].
  assert (Sq : 0 <= FF (2 * lp (S n) + 4) * FF (2 * lp (S n) + 4)) by apply Z.square_nonneg.
  refine (memo_nextG (S (S n)) _ (levelTime (S n)) ltac:(lia) (level_long (S n) Hm _ _ R _ _) (level_long (S n) Hm _ _ R _ _)); [lia|].
  unfold shifted, readY, aL. lia.
Qed.
(* Later files read the stacks through seq_runs, and the size through lp_pk, lp_S and lev_pa. *)
#[global] Opaque seqA seqB register_late.lp.
End counter_levels.

Module counter_first_gap.
Import register_jump size_costs.
Local Open Scope Z_scope.
Lemma KdU_bnd q : (1 <= q)%nat -> price_register.tollL q + 4 <= 10 * Z.of_N (LpN q).
Proof.
  intro Hq. pose proof (toll_gen q). lia.
Qed.
End counter_first_gap.

Module counter_level_three.
Import register_climb counter_cycle counter_level counter_levels.
Local Open Scope Z_scope.
Local Open Scope N_scope.
(* The start of level three, as the run from the blank tape reaches it, and the
   frozen word that lies on its far side. *)
Definition start3 := counter_cycle.Start (register_late.lp 1) (seqA 0) (counter_visit.visitP 1 0)
  start_number.Fb00_e2 (frozen_word.fzB 3835 ([S1] *> 0inf)).
End counter_level_three.
