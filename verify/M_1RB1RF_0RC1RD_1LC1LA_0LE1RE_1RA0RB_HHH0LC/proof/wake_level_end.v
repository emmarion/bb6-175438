(* The register at the end of a level wakes the frozen word, and the cells up to the next marker. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require counter_last_visit.
From L3 Require Import counter_level counter_levels counter_step frozen_word register_size.
Import ListNotations.

Module wake_level_end.
Import sweep_tape register_jump counter_level size_level counter_visit_gap list_read frozen_word register_state register_cells reading_step
 reading_table register_head tape_walk contact_child_words.
Local Open Scope Z_scope.
Lemma fz_cells p : N.of_nat (register_jump.rl (Tp :: T1 :: fzr p)) = (11 + 6 * N.of_nat p + kapG 2 p)%N.
Proof.
  rewrite fzr_eq.
  rewrite (rl_regP [0%nat]), blk_len by reflexivity. unfold word_block.kapG. rewrite (top_blk 2). cbn [hc]. lia.
Qed.
Theorem need_real ka : (3 <= ka)%nat -> wakeNeed (P0K ka) (P0K ka) = usualNeed (P0K ka) (P0K ka).
Proof.
  intro Hk. apply usual_need. destruct (P0K_words ka ltac:(lia)) as (_ & KB & _). pose proof (fz_cells (P0K ka)). rewrite fzcl_eq. lia.
Qed.
Lemma GK_mod4 m0 j : (1 <= m0)%nat -> exists m, GK (m0 + 2) j = 4 * m.
Proof.
  intros Hm. pose proof (GK_val m0 Hm j) as E.
  exists (GK (m0 + 2) j / 4). lia.
Qed.
(* Without a head digit a register reads the train of a frozen word of size p down to the value zero. *)
Lemma reads_short p q I x : let J := absI I (dtsN p) in (bres I <= 2)%nat -> 0 <= J ->
  StepOKL (KE, [], q, I) (train Short p (N.to_nat x)) (tlenN (dtsN p) + (14 + N.to_nat x)) (K1, [], (2 + (q + p))%nat, 16 * J + 16 - Z.of_N x).
Proof.
  intros J B P1. assert (B1 : (bres J <= 2)%nat).
  { destruct p as [|p]; [exact B|]. pose proof (absI_train (S p) I) as E. cbv zeta in E. fold J in E. rewrite fourS in E. unfold bres. lia. }
  refine (train_ok Short p x _ _ _ (exact_train KE [] p ltac:(discriminate) eq_refl q I (or_intror (conj eq_refl B)) _ ltac:(discriminate)) _); [unfold lval; cbn [hv]; fold J; lia|]. fold J.
  apply (read_keep _ _ _ _ _ _ (Row K1 false 2 16)); cbn [kind more plus]; [|reflexivity| |reflexivity|reflexivity|rewrite p4_2; lia].
  - destruct (bres J) as [|[|[|b]]]; [reflexivity..|lia].
  - unfold Room. cbn. repeat split; (lia || discriminate).
Qed.
(* The register reads that train and one marker with H blanks behind it. *)
Lemma reads_stop p q I x H : let q1 := (2 + (q + p))%nat in let V := 16 * absI I (dtsN p) + 16 - Z.of_nat x in
  (bres I <= 2)%nat -> Z.of_nat x mod 4 = 1 -> 24 <= V -> V + 9 <= 4 * p4 q1 -> (6 <= H)%nat ->
  exists len, StepOKL (KE, [], q, I) (fun r => train Short p x (mk6 *> [S0]^^H *> r)) len (K1, [], S q1, 4 * V + 28 - Z.of_nat H).
Proof.
  intros q1 V B Hx V1 V2 HH. pose proof (reads_short p q I (N.of_nat x) B ltac:(unfold V in V1; lia)) as T. rewrite Nat2N.id, nat_N_Z in T. fold q1 V in T.
  assert (M : Read (K1, [], q1, V) Mark (N.of_nat H) (K1, [], S q1, 4 * V + 28 - Z.of_nat H)).
  { assert (BV : bres V = 1%nat) by (unfold bres, V; clear - Hx; lia).
    apply (read_keep _ _ _ _ _ _ (Row K1 false 1 28)); cbn [kind more plus]; rewrite ?BV, ?p4_1; try reflexivity; [|clear; lia].
    unfold Room. rewrite BV. cbn [fee least turn plus length]. clear - V1 V2 HH. repeat split; lia. }
  unfold Read in M. rewrite Nat2N.id in M. eexists. exact (StepOKL_trans _ _ _ _ _ _ _ T M).
Qed.
End wake_level_end.

Module wake_level_count.
Import size_level counter_level_numbers counter_stop child_behind_parent register_late counter_level list_read word_even_child counter_visit_gap
 counter_even_word counter_last_visit.
Local Open Scope Z_scope.
#[local] Set Default Proof Using "All".
Section LevelCount.
Variables (m0 : nat).
Hypothesis Hm : (1 <= m0)%nat.
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation F := (FF (2 * lp m0 + 4)).
(* The cells of the list and of the register at the stop: the input of the last visit, up to a term of the level. *)
Definition KspE : Z := counter_even_word.lastA m0 - 264 * a - 82.
(* The constant of the size of the register that the left end starts *)
Lemma end_Tthr : word_cell_count.Tthr (S (4 * p + 11)) = 12 * Z.of_nat p + 38.
Proof.
  pose proof (kap1_Sq (m0 + 2) ltac:(lia)) as K. pose proof (counter_visit_gap.P0K_real m0 Hm) as Pe. rewrite Pe in K.
  replace (2 * (2 * p + 3) + 5)%nat with (4 * p + 11)%nat in K by lia. unfold word_cell_count.Tthr, word_cell_count.k1. rewrite word_top.kapZ_eq, K. lia.
Qed.
Definition ClE : Z := KspE + 3 * GK (m0 + 2) (listEnd (m0 + 2)) + 28 * Z.of_nat p + 112.
Lemma KspE_bounds : 0 <= KspE /\ KspE mod 4 = 0.
Proof.
  split.
  { pose proof (last_range m0 Hm). pose proof (last_count m0 Hm). destruct (last_size m0 Hm) as (_ & _ & _ & A5 & AP & _). unfold KspE. destruct (Nat.even m0); lia. }
  destruct (last_count m0 Hm) as (_ & _ & M4). unfold KspE. lia.
Qed.
(* Of the time of a level the rest of the proof reads its size (level_time) and this residue. *)
Lemma time_mod : levelTime m0 mod 4 = 3.
Proof.
  pose proof (child_price (2 * p + 4) (landY m0 - 2)) as E. pose proof (FF_LpN (2 * p + 4)) as L. unfold stepTime, childToken.
  pose proof (stop_mod m0 Hm) as Y. unfold stopY in Y. pose proof (proj2 KspE_bounds) as K. unfold KspE in K.
  rewrite counter_step_price.FF_P4 in E, L. set (s := p4 p * p4 p) in *. set (f := childPrice _ _) in *. clearbody f.
  replace (22 * (4096 * s) * (4096 * s) - 30 * (4096 * s) * (landY m0 - 2)) with (4 * (s * (22 * 1024 * 4096 * s - 30 * 1024 * (landY m0 - 2)))) in E by ring.
  set (u := s * _) in E. clearbody u. unfold landY in *. lia.
Qed.
Lemma ClE_mod : exists c, ClE = 4 * c.
Proof.
  destruct (wake_level_end.GK_mod4 m0 (listEnd (m0 + 2)) Hm) as [g G]. pose proof (proj2 KspE_bounds) as K.
  exists (KspE / 4 + 3 * g + 7 * Z.of_nat p + 28). unfold ClE. rewrite G. lia.
Qed.
Lemma ClE_pos : 0 <= ClE.
Proof. destruct KspE_bounds. pose proof (GK_low (m0 + 2) ltac:(lia) (listEnd (m0 + 2))). unfold ClE. lia. Qed.
Lemma ClE_cap : ClE + 1000 * (a + 1) <= F.
Proof.
  destruct (last_size m0 Hm) as (_ & _ & _ & A5 & AP & P6). pose proof (lastA_cap m0 Hm) as A. pose proof (lev_pa m0) as Pa.
  pose proof (GK_room m0 Hm (listEnd (m0 + 2)) 0 ltac:(lia)) as Cap. pose proof (Z.mul_le_mono_nonneg_r _ _ (p4 p) ltac:(lia) P6).
  rewrite counter_step_price.FF_P4. unfold ClE, KspE. lia.
Qed.
(* THE REGISTER THAT THE LEFT END STARTS. It finds x blanks in front of a marker, whatever register has left them. Its value is the price of
   the row, less the letters. In the unit D, the top of its range, this value and the blanks are together between 1/3 and 2/3. *)
Definition landingAt (x : Z) : Z := levelTime m0 + readY (S m0) - (x + 2) - p4 (S (4 * p + 11)) - 2.
Theorem landing_law x : let D := p4 (S (4 * p + 11)) in
  F * F = D /\ 1000 * (a + 1) <= F /\ D + 100 * F <= 3 * (landingAt x + x) <= 2 * D - 99 * F.
Proof.
  intro D. assert (E : F * F = D) by (unfold FF, D; rewrite <- p4plus; f_equal; lia).
  destruct (counter_levels.level_time m0 Hm) as [_ T]. rewrite Z.pow_2_r, E in T. pose proof ClE_cap. pose proof ClE_pos. pose proof (lev_am m0).
  unfold landingAt, readY. rewrite aL_S. fold D. lia.
Qed.
End LevelCount.
(* The size q of the register of a level, in the letters of the table of the level. *)
Notation qE m := (4 * lp (S m) + 11)%nat.
Lemma size_unit m : let k := (S m + 2)%nat in qE m = (PK k + 3)%nat /\ register_size.p4 (S (qE m)) = 256 * register_size.p4 (PK k).
Proof.
  intro k. pose proof (P0K_real (S m) ltac:(lia)) as E. fold k in E. assert (Q : qE m = (PK k + 3)%nat) by (unfold PK; lia).
  split; [exact Q|]. replace (S (qE m)) with (4 + PK k)%nat by lia. exact (register_size.p4plus 4 _).
Qed.
End wake_level_count.
