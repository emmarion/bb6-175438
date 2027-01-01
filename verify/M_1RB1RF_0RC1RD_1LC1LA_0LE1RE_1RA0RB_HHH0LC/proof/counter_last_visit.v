(* The last visit of an early level and the register that stops the level. *)
From L3 Require register_view price_left register_cost register_late list_read counter_stop counter_even_word counter_visit
 counter_start sweep_round train_left fall_early_word.
From L3 Require Import child_collision counter_pass counter_table counter_levels counter_level register_size.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
Import child_behind_parent machine_rules sweep_tape sweep_round register_round register_jump word_block counter_cycle counter_pass register_late
 counter_level counter_level_numbers child_cost fall_early_value.
From Coq Require Import List NArith ZArith.
From L3 Require counter_visit_gap.
Import counter_pass_even counter_seed counter_level counter_level_sizes counter_even_word counter_visit counter_level_stop counter_visit_gap list_read counter_levels.

Local Open Scope Z_scope.
Import size_level price_left counter_stop.
Section Defs.
Variables (m0 : nat).
Local Notation stopM := (stopM (Nat.even m0) m0).
Local Notation stopQ := (stopQ (Nat.even m0) m0).
Local Notation stopP := (stopP (Nat.even m0) m0).
(* The register of the stop reads the growth of the input since the last visit, and its gap is the one that the table of the level leaves for the
   row of that visit. *)
Definition stopY : Z := stopA (Nat.even m0) m0 - lastA m0 + landY m0 - 2.
Definition stopF : N := Z.to_N (fall_early.exitV stopQ stopM stopP + 4 - stopY).
(* The block that the register of the stop leaves on the left side. *)
Definition stopBlock : list nat := let q := (2 * lp m0 + 5)%nat in let e := fall_early_word.settle q in
  let w := fall_early_word.landed q (fall_early.exitV stopQ stopM stopP + 4 - Z.of_N e) in
  fall_early_word.block (dg w ++ [0%nat]) (N.to_nat (stopF - e)) (Z.to_nat (exitB stopQ stopM stopP + 3 + Z.of_N e - Z.of_N (cellsW w))).
Variable TA : list N.
Definition stopBase : side := register_view.pile (levelTail m0 TA).
Definition stopStack : side := ls stopBase stopBlock.
End Defs.
Section Value.
Variables (m0 : nat).
Hypothesis Hm : (1 <= m0)%nat.
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation k := (kOf m0).
Local Notation b := (Nat.even m0).
Local Notation P := (p4 (lp m0)).
Local Notation E := (16 ^ Z.of_nat (kOf m0)).
Local Notation y := (lastY m0).
Local Notation V := (fall_early.exitV (stopQ (Nat.even m0) m0) (stopM (Nat.even m0) m0) (stopP (Nat.even m0) m0)).
Lemma stop_gap : Z.of_N (stopF m0) = V + 4 - stopY m0 /\ 1000 * P <= Z.of_N (stopF m0).
Proof using Hm.
  destruct (last_turn m0 Hm) as [_ T]. destruct (last_size m0 Hm) as (_ & _ & _ & A5 & AP & P6). pose proof (last_range m0 Hm) as VP. pose proof (last_count m0 Hm) as AV.
  unfold stopF, stopY, landY in *. destruct b; lia.
Qed.
Lemma lastA_cap : lastA m0 <= 300 * (P * P).
Proof using Hm. pose proof (last_range m0 Hm). pose proof (last_count m0 Hm). pose proof (P4_big m0). destruct b; lia. Qed.
(* THE SIZE OF THE STOP, in the price y of the last visit. The parity only enters in the terms of low degree. *)
Theorem stop_val : let c := if b then 4 else 1 in
  c * stopY m0 = P * (c * (4096 * P - 1920 * y) + 384 * (landY m0 - 2) + c * (24 * c + 8)) - 12 * c * c * y + c * (4 * landY m0 - 8).
Proof using Hm.
  cbv zeta. unfold stopY. destruct (last_turn m0 Hm) as [V1 A1]. destruct (last_num m0) as (_ & EQ & _). destruct (last_value m0) as [_ VP]. pose proof (last_row m0) as R.
  destruct b; rewrite <- EQ in *; lia.
Qed.
Theorem stop_range : (if b then 145 else 3072) * (P * P) <= stopY m0 <= (if b then 512 else 3200) * (P * P).
Proof using Hm.
  pose proof stop_val as Y. cbv zeta in Y. destruct (last_size m0 Hm) as (EA & W1 & WP & A5 & AP & P6). unfold landY in *.
  match type of Y with _ = P * ?w - _ + _ => set (W := w) in Y end.
  assert ((if b then 584 else 3073) * P <= W <= (if b then 2044 else 3199) * P) as [L U] by (unfold W; destruct b; lia). clearbody W.
  pose proof (Z.mul_le_mono_nonneg_l _ _ P ltac:(lia) L). pose proof (Z.mul_le_mono_nonneg_l _ _ P ltac:(lia) U). pose proof (Z.mul_le_mono_nonneg_r _ _ P ltac:(lia) P6).
  destruct b; lia.
Qed.
Lemma stop_mod : stopY m0 mod 4 = 0.
Proof using Hm.
  unfold stopY. destruct (last_turn m0 Hm) as [V1 A1]. destruct (last_count m0 Hm) as (_ & M1 & M2). unfold landY in *. lia.
Qed.
(* THE STOP. The register of the stop meets the frozen word behind its gap and leaves a row of digits on the left side. Only the value of the row
   and its cells are known, whatever its digits are. Every later wake of the stop reads just these two numbers (fall_early_word.row_rep). *)
Theorem stop_pass : fall_early_word.Row (2 * p + 5) 1 (2 * p4 (2 * p + 6) - 4 - 2 * stopY m0) (lastA m0 - 80 * a + 8 * Z.of_nat p + 4) (stopBlock m0) /\ forall l R,
  row_visit.freshReg (stopM b m0) (stopP b m0) l (
    train_left.train train_left.Long (stopQ b m0) (N.to_nat (stopF m0)) (register_cost.WOv (S (2 * p + 3)) *> [S0]^^(debc (2 * p + 3)) *> R)) -[tm]->+
  cfgR (ls l (stopBlock m0)) 2 (regP [0%nat] (wFresh (2 * p + 3))) R.
Proof using Hm.
  destruct (level_stop m0 Hm) as (CX & _). destruct stop_gap as [EF F41]. pose proof (stop_width b m0) as Wd. pose proof stop_range as YR. pose proof stop_mod as Ym.
  pose proof (P4_big m0) as PL. pose proof (lev_pa m0) as Pa. pose proof (pow4_lin p) as XP.
  pose proof (Z.mul_le_mono_nonneg_r 1000000 P P ltac:(lia) ltac:(lia)) as PP. pose proof (double_power p 6) as Q6. change (p4 6) with 4096 in Q6.
  assert (Y0 : 0 < stopY m0) by (destruct b; lia).
  assert (EB : exitB (stopQ b m0) (stopM b m0) (stopP b m0) + Z.of_N (stopF m0) = lastA m0 - 4 * Z.of_nat p - 80 * a - 44) by (rewrite EF; unfold stopY, stopA, exitRow, exitB, landY; lia).
  pose proof (arrives _ _ _ CX) as At. replace (stopM b m0 + stopQ b m0 + 3)%nat with (2 * p + 5)%nat in At by lia.
  unfold stopBlock. cbv zeta in *. set (V := fall_early.exitV _ _ _) in *. set (B := exitB _ _ _) in *. set (F := stopF m0) in *. assert (V4 : V mod 4 = 0) by apply exitV_4.
  assert (Se : Z.of_N (fall_early_word.settle (2 * p + 5)) + 8 <= 1000 * P) by (unfold fall_early_word.settle; lia). set (s := fall_early_word.settle (2 * p + 5)) in *.
  pose proof (fun l R => fall_early_word.lands (2 * p + 5) F V B l (register_cost.WOv (S (2 * p + 3)) *> [S0]^^(debc (2 * p + 3)) *> R) _ ltac:(clear - F41 Se; lia) V4 At) as G.
  cbv zeta in G. fold s in G. set (W := fall_early_word.landed _ _) in *. destruct (G 0inf 0inf) as (LW & EW & n0 & N0 & _).
  pose proof (proj1 (digit_repair.digit_repair.word_sums W 0 0)) as Vd. change (fst (digit_sum.stD _ _)) with (digit_sum.fs (dg W ++ [0%nat])) in Vd. rewrite Z.mul_0_r, Z.add_0_l in Vd.
  assert (LD : length (dg W ++ [0%nat]) = (2 * (2 * p + 5) + 1)%nat) by (rewrite length_app, word_cell_count.dg_len', LW; reflexivity).
  assert (Dd : Z.of_nat (dsum (dg W ++ [0%nat])) = Z.of_N (cellsW W)) by (rewrite word_cell_count.dsum_app; cbn [dsum]; pose proof (word_cell_count.dsum_dg W); lia).
  pose proof (fun n => fall_early_word.push (2 * p + 3) (dg W ++ [0%nat]) (N.to_nat (F - s)) n (2 * p + 5) 1 ltac:(clear; lia) (digit_repair.digit_repair.Inv_dg0 W ltac:(clear - EW EF F41 Se Y0; lia)) LD ltac:(clear; lia)
    ltac:(rewrite Vd, EW; unfold s, fall_early_word.settle; clear - V4; lia) ltac:(rewrite Vd, EW; clear - EF F41 Se Y0; lia)) as Q.
  split.
  - destruct (Q (Z.to_nat (B + 3 + Z.of_N s - Z.of_N (cellsW W)))) as (Row & _). rewrite Vd, EW in Row. fold (stopBlock m0). unfold s, B, V, F, W in Row.
    match type of Row with fall_early_word.Row _ _ ?v ?c _ => replace (2 * p4 (2 * p + 6) - 4 - 2 * stopY m0) with v;
      [replace (lastA m0 - 80 * a + 8 * Z.of_nat p + 4) with c; [exact Row|]|]; fold V B F s W end.
    + clear - N0 EF F41 Se EB LD Dd. lia.
    + rewrite LD. replace (2 * (2 * p + 5) + 1)%nat with (2 * (2 * p + 5) + 1 + 0)%nat by (clear; lia). rewrite (raw_register.pow_dig _ 0 (Nat.le_0_l 1)). replace (2 * p + 6)%nat with (S (2 * p + 5)) by (clear; lia).
      pose proof (register_size.fourS (2 * p + 5)). clear - H EW EF F41 Se. lia.
  - intros l R. destruct (G l R) as (_ & _ & n & N & Go). eapply evstep_progress_trans; [exact Go|]. replace (Z.to_nat _) with n by lia. exact (proj2 (Q n) l R).
Qed.
End Value.
Section First.
Variables (m0 : nat).
Local Notation p := (lp m0).
Local Notation k := (kOf m0).
Local Notation ka := (m0 + 2)%nat.
Local Notation b := (Nat.even m0).
Hypothesis Hm : (1 <= m0)%nat.
Local Notation P0 := (P0K ka).
Local Notation J := (listEnd ka).
Lemma WOv_mem X : register_cost.WOv (2 * p + 4) *> X = child_collision.D7 (child_collision_stack.Vpl (S P0)) X.
Proof.
  rewrite (P0K_real m0 Hm), child_behind_parent.WOv_D7.
  replace (2*p+4)%nat with (S (2*p+3)) by lia. reflexivity.
Qed.
Lemma list_k : (J <= k <= S J)%nat.
Proof. rewrite (list_end m0 Hm). pose proof (kOf_ge2 m0). destruct (Nat.even m0); lia. Qed.
Variables (TA TB : list N).
Hypothesis St : lvSt m0 TA TB.
(* The run may begin with visit 0 or with visit 1. Visit j reads its own blanks. Behind them lies the list so far, from the gap i0 on, and its next gap stands in front of it. *)
Variable i0 : nat.
Hypothesis First : (i0 <= 1)%nat.
Local Notation gaps n := (map (fun i => Z.to_nat (GK ka i)) (rev (seq i0 n))).
Local Notation visit j T := (Start p (visK p TA (startY m0) (landY m0) j) (visitP m0 j) (visitU m0 j) ([S0]^^4 *> T)).
Lemma to_visit R n : (i0 + n <= k)%nat -> visit i0 R -[tm]->* visit (i0 + n) (memR P0 4 (gaps n) R).
Proof.
  pose proof list_k. induction n as [|n IH]; intro Hn; [rewrite Nat.add_0_r; apply evstep_refl|]. eapply evstep_trans; [exact (IH ltac:(lia))|]. rewrite (Nat.add_succ_r i0).
  pose proof (counter_start.visit_next m0 Hm TA TB St (i0 + n) 4 (memR P0 4 (gaps n) R) ltac:(lia)) as Run.
  rewrite (visit_free m0 Hm (i0 + n) ltac:(lia)), !Start_split, lpow_add, Str_app_assoc, WOv_mem in Run. rewrite seq_S, rev_app_distr. exact (progress_evstep _ _ _ Run).
Qed.
(* THE LAST VISIT. At an odd level it is a visit as every other. At an even level one more row comes back, and its register takes two markers and keeps a letter.
   So it stands in front of lastQ markers, over the tail of the level. *)
Lemma last_takes R : visit i0 R -[tm]->*
  row_visit.freshReg (stopM b m0) (lastP m0) (register_view.pile (levelTail m0 TA))
    (train_left.train train_left.Long (lastQ m0) (N.to_nat (visitU m0 (S J))) ([S0]^^4 *> memR P0 4 (gaps (S J - i0)) R)).
Proof.
  pose proof (two_ok m0 Hm) as Two. destruct (shift_num m0 Hm) as (Lm1 & _ & L2 & SY & _). pose proof list_k as Lk.
  pose proof (last_crosses m0 Hm) as (_ & _ & Top & _). pose proof (lp_pos m0) as Hp. pose proof (kOf_ge2 m0) as K2. pose proof (lev_pa m0) as Pa.
  pose proof (visit_free m0 Hm J (le_n J)) as Free. pose proof (to_visit R (k - i0) ltac:(lia)) as Go. replace (i0 + (k - i0))%nat with k in Go by lia.
  rewrite (list_end m0 Hm) in *. unfold lastP, lastQ, lastY, lastJ in *. destruct (Nat.even m0) eqn:E; cbn [stopM stepTail] in *.
  - eapply evstep_trans; [exact Go|]. clear Go. replace (gaps (S k - i0)) with (Z.to_nat (GK ka k) :: gaps (k - i0)) by (replace (S k - i0)%nat with (S (k - i0)) by lia; rewrite seq_S, rev_app_distr; replace (i0 + (k - i0))%nat with k by lia; reflexivity).
    pose proof (counter_start.visit_back m0 Hm TA TB St k 4 (memR P0 4 (gaps (k - i0)) R) (le_n k)) as Back. rewrite Start_split in Back.
    eapply evstep_trans; [exact (progress_evstep _ _ _ Back)|]. eapply evstep_trans; [exact (counter_start.visit_lands m0 Hm TA TB St k 0 _ (le_n k))|].
    rewrite Free. specialize (Two eq_refl (6 * Lp (p - 1))%nat). rewrite Lp6_Z in Two.
    assert (EP : 4 * shiftY p (visitY m0 (S k)) + 6 * LN_ (S (S p)) - 6 * LN_ (p - 1) = 16 * visitY m0 (S k) + 94 * p4 p) by lia.
    match goal with |- row_visit.freshReg _ _ _ (train_left.train _ _ _ ?r) -[tm]->* _ => pose proof (reent_run (S p) _ _ _ (register_view.pile (visK p TA (startY m0) (landY m0) k))
      (train_left.train train_left.Long (p - 1) (N.to_nat (visitU m0 (S k) + N.of_nat (4 + Z.to_nat (GK ka k)))) r) ltac:(lia) (Two ltac:(lia))) as O end.
    rewrite !Lp6_Z in O. fold (shiftY p (visitY m0 (S k))) in O. rewrite EP in O.
    assert (ET : train_left.dts (S p) = (6 * Lp p :: 6 * Lp (p - 1) :: train_left.dts (p - 1))%nat)
      by (clear - Hp; destruct p as [|q]; [lia|]; replace (S q - 1)%nat with q by lia; reflexivity).
    rewrite N2Nat.inj_add, Nat2N.id, train_left.train_zeros, lpow_add, Str_app_assoc, WOv_mem in O. rewrite N2Nat.inj_add, Nat2N.id, train_left.train_zeros, lpow_add, Str_app_assoc, WOv_mem.
    unfold train_left.train at 1. rewrite ET. exact O.
  - replace (S (k - 1)) with k by lia. exact Go.
Qed.
(* It overflows, and its row of lastA - 2 blanks stands in front of the list of the level. *)
Theorem last_row R : visit i0 R -[tm]->+
  walk_left_end.Barr0 (register_view.returned (levelTail m0 TA) ([S0]^^(Z.to_nat (lastA m0 - 2)) *> register_cost.WOv (2*p+4) *> [S0]^^4 *> memR P0 4 (gaps (S J - i0)) R)).
Proof.
  eapply evstep_progress_trans; [exact (last_takes R)|].
  destruct (last_value m0) as [EV _]. assert (EJ : lastJ m0 = S J) by (rewrite (list_end m0 Hm); pose proof (kOf_ge2 m0); unfold lastJ; destruct (Nat.even m0); lia).
  rewrite EJ in EV. pose proof (stop_width b m0) as Wd. destruct (last_num m0) as (EQ & _).
  pose proof (fun T => fresh_row (stopM b m0) (lastQ m0) (lastP m0) (levelTail m0 TA) (visitU m0 (S J)) (2 * p + 4) 0 T (last_crosses m0 Hm) ltac:(lia)
    ltac:(fold (lastV m0); rewrite EV, (spill_val m0 Hm); pose proof (visit_pos m0 Hm (S J) ltac:(pose proof (proj1 (list_fits m0 Hm J) (le_n J)); lia)); unfold visitU; lia)) as O.
  specialize (O ([S0]^^4 *> memR P0 4 (gaps (S J - i0)) R)). rewrite Str_app_assoc in O. exact O.
Qed.
(* THE STOP. The row of the last visit turns to the register of the stop, as in the table, and this register passes the list. *)
Theorem stop_real R : visit i0 R -[tm]->+
  cfgR (stopStack m0 TA) 2 (regP [0%nat] (wFresh P0)) (memR P0 4 (gaps (S J - i0)) R).
Proof.
  destruct (stop_gap m0 Hm) as [EF F41].
  assert (Hcc : debc (2 * p + 3) = 4%nat) by (rewrite <- (P0K_real m0 Hm); exact (debc_K ka ltac:(lia))).
  assert (A2 : 2 <= lastA m0) by (pose proof (last_range m0 Hm); pose proof (last_count m0 Hm); pose proof (P4_big m0); destruct (Nat.even m0); lia).
  eapply progress_trans; [exact (last_row R)|].
  eapply evstep_progress_trans.
  - apply (level_turns m0 Hm _ _ St (lastA m0) A2); [fold (stopA (Nat.even m0) m0); unfold stopY in EF; lia].
  - match goal with |- context [Z.to_N ?z] => replace (Z.to_N z) with (stopF m0) by (unfold stopF, stopY, stopA; f_equal; lia) end.
    destruct (stop_pass m0 Hm) as (_ & Run). specialize (Run (stopBase m0 TA) (memR P0 4 (gaps (S J - i0)) R)).
    rewrite Hcc in Run. replace (2 * p + 4)%nat with (S (2 * p + 3)) by lia. rewrite (P0K_real m0 Hm) in *. exact Run.
Qed.
End First.
