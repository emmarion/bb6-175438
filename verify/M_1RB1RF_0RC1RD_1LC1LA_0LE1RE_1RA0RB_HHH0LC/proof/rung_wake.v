(* A small register wakes the frozen word with too little room and descends rung by rung. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require register_end wake_frozen.
From L3 Require Import child_collision frozen_word row_visit.
Import register_state wake_frozen register_round register_jump train_left register_cells machine_rules sweep_tape sweep_round row_visit register_head
 word_value frozen_word register_end.
Local Open Scope nat_scope.
Lemma tlen_dts P : 1 <= P -> tlenN (dtsN P) = 4 * P + 2 * Lp P - 2.
Proof. intro H. pose proof (mass_formula P). pose proof (Lp_Z P) as L. rewrite fourS in L. lia. Qed.
Lemma word_cells P g : 1 <= P -> frozen_word.fzcl P + (N.to_nat (wakeNeed P P) + g) + 6 = tlenN (dtsN P) + (14 + g) + 6 * Lp P + 6.
Proof. intro H. rewrite (tlen_dts P H). pose proof (wake_room P P ltac:(lia)). pose proof (Lp_pos P). lia. Qed.
Lemma Tthr_fzcl q : 1 <= q -> (word_cell_count.Tthr (S q) = Z.of_nat (rl (Tp :: T1 :: fzr q)) - 4 * Z.of_nat q - 6)%Z.
Proof.
  intro Hq. pose proof (Lp_ge5 q Hq) as H5. rewrite fzr_eq.
  pose proof (rl_regP [0] (blk q (Lp q - 2)) eq_refl) as C0. rewrite blk_len in C0. cbn [hc] in C0. rewrite C0.
  unfold word_cell_count.Tthr, word_cell_count.k1. rewrite word_top.kapZ_eq. unfold word_block.kapG. rewrite (top_blk 1), (child_collision_stack.WP_split q Hq). cbn [word_block.cellsW]. change (word_block.ccl pA) with 1%N. lia.
Qed.
(* The gap behind the word on the rung q: what its next reader needs, and what is left of the older word of size P1. *)
Definition gapY (q P1 e:nat) : N := (wakeNeed q q+(6*LpN P1-8*LpN q-2*N.of_nat e-20))%N.
(* The room e in which the register comes to its end at the size q: it pays the way, and the register does not get further. *)
Definition bandR (q e : nat) : Prop := 36 * q + 44 <= 2 * e /\ e + 11 <= 6 * Lp q.
(* The short life of a fresh register of size q in front of a frozen word: it wakes the word and freezes in the train that the word leaves.
   Whether its head digit has turned when it meets the word is not asked: the value is the same. *)
Theorem small_life d q P1 e r1 g : d <= 4 -> 2 <= q -> q + 1 <= P1 -> bandR q e ->
  r1 + letters (atRound q (S d)) + 2 * q + 3 * d = e + 4 ->
  forall l r,
    cfgR l 2 (regP [0] (atRound q (S d))) (tc tE *> [S0]^^r1 *> fzB P1 ([S0]^^(N.to_nat (wakeNeed P1 P1) + g) *> r)) -[tm]->*
    ready l ([S0]^^(3 * e + (26 - 3 * d)) *> fzB q ([S0]^^(N.to_nat (gapY q P1 e)) *> train Short P1 g r)).
Proof.
  intros Hd Hq HP (B1 & B2) Hr l r. pose proof (Lp_ge5 q ltac:(lia)) as H5.
  assert (HLP : 4 * Lp q + 1 <= Lp P1) by (pose proof (word_top.LpN_mono (S q) P1 ltac:(lia)) as M; rewrite !LpN_eq in M; cbn [Lp] in M; lia).
  pose proof (visit_landing.Tthr_range (S q)) as CX. pose proof (Lp_Z q) as P4. rewrite fourS in P4.
  destruct (ew_blk q (Lp q - S d) ltac:(lia)) as (O0 & W0).
  pose proof (blk_len q (Lp q - S d)) as L0. set (w0 := blk q (Lp q - S d)) in *.
  (* its value over the gap r1 *)
  set (I0 := (3 * Z.of_nat (Lp q) - 7 - Z.of_nat e)%Z). assert (EW : (Ew w0 = I0 + Z.of_nat r1)%Z) by (unfold I0; lia).
  destruct (raw_register.of_letters KE [0] q I0 w0 (N.of_nat r1)) as (x0 & Rx0 & Cx0 & CL);
    [split; [intros X; rewrite X in L0; cbn [length] in L0; lia|]; split; [exact L0|]; split; [reflexivity|]; unfold Eh; rewrite L0; change (hv [0]) with 0%Z; rewrite nat_N_Z, Z.mul_0_l, Z.sub_0_r; exact EW|pose proof (word_bounds.cellsW_le w0); pose proof (register_climb.Lp_ge q); lia|].
  assert (HV : raw_register.whole [0] q (I0 + Z.of_nat (bres I0)) = (I0 + Z.of_nat (bres I0) + p4 (S q))%Z)
    by (unfold raw_register.whole; cbn [length]; lia).
  destruct (bres_spec I0) as (d0 & D0 & B0).
  destruct (wakes_frozen [0] q I0 P1 g eq_refl Hq ltac:(lia) ltac:(rewrite HV, fourS; destruct (bres I0) as [|[|b0]]; cbn [frozen_contact.need]; unfold I0 in *; lia)
    ltac:(rewrite HV; cbn [length]; rewrite fourS; unfold I0 in *; lia) x0 (N.of_nat r1) Rx0) as (x & G1 & k & Rx & BZ & R1). cbn [length] in Rx, R1. change (1 + q) with (S q)
      in Rx, R1.
  set (I1 := (4 * (1 + Z.of_nat 1) * register_size.p4 q - 2 * I0 - 4 - Z.of_nat (6 * Lp P1))%Z) in *.
  assert (E1 : (I1 = 2 * Z.of_nat e + 12 - Z.of_nat (6 * Lp P1))%Z) by (unfold I1, I0; rewrite fourS in *; lia).
  destruct (own_end KE [] (S q) I1 x G1 ltac:(lia) Rx ltac:(lia) ltac:(rewrite E1; unfold endNeed; lia) l (k + 2) (train Short P1 g r)) as (Zc & RF & QF).
  pose proof (raw_register.run_cells _ _ _ _ _ _ _ _ _ _ _ _ (word_fzB P1 (N.to_nat (wakeNeed P1 P1) + g)) (word_train Short P1 g) (fun l0 r0 => progress_evstep _ _ _ (R1 l0 2 r0))) as Q.
  change (length (cells Short)) with 14 in Q. rewrite (word_cells P1 g ltac:(lia)), CL, cl_P, L0 in Q by (discriminate || reflexivity).
  cbn [hc kT tlen tc length] in Q. unfold endGap in QF. cbn [tofs length] in QF.
  replace (Z.to_nat (- endNeed (KE, [], S q, I1))) with (N.to_nat (gapY q P1 e)) in RF
    by (pose proof (Tthr_fzcl q ltac:(lia)); pose proof (wake_room q q ltac:(lia)) as Wq; rewrite fzcl_eq in Wq; pose proof (LpN_eq P1); pose proof (LpN_eq q); rewrite E1; unfold endNeed, gapY; clear - B2 HLP H5 H H0 H1 Wq; lia).
  replace Zc with (3 * e + (26 - 3 * d)) in RF by lia.
  unfold endTail, leftBy in RF. cbn [length freeze_tape isV] in RF. replace (S (S (S q - 2)) - 1) with q in RF by lia.
  specialize (R1 l 2 r). rewrite Cx0, Nat2N.id in R1. exact (progress_evstep _ _ _ (progress_trans _ _ _ _ R1 RF)).
Qed.
(* THE DESCENT. In too little room the word of size q + i wakes, loses i sizes and stops as the word of size q; the way back leaves i gaps behind the first.
   Each of these gaps is 6 Lp j for a size j that was lost, and the last one is 3 e + 20. When the word is opened (d = 1), it starts one round earlier. *)
Section Ladder.
Variables (q P1 e g : nat).
Hypotheses (Hq : 2 <= q) (HE : bandR q e) (HP : q + 1 <= P1).
Definition rungGap i (z : N) := z = N.of_nat (3 * e + 20) \/ exists j, q < j <= q + i /\ z = (6 * LpN j)%N.
Local Notation older r := (fzB P1 ([S0]^^(N.to_nat (wakeNeed P1 P1) + g) *> r)).
Local Notation left ms r := (trainR (map N.to_nat ms) (fzB q ([S0]^^(N.to_nat (gapY q P1 e)) *> train Short P1 g r))).
Lemma grow_i i : 8 * Lp q + 5 * i <= 8 * Lp (q + i).
Proof. clear Hq HE HP. induction i as [|i IH]; [replace (q + 0) with q by lia; lia|]. replace (q + S i) with (S (q + i)) by lia. cbn [Lp]. lia. Qed.
Lemma deep_life i : let Q := q + i in exists z ms, length ms = i /\ Forall (rungGap i) (z :: ms) /\ forall d G, d <= 1 ->
  G + letters (atRound Q (3 + d)) + 8 * Lp q + 2 * Q + 2 + 3 * d = e + 8 * Lp Q -> forall l r,
    cfgR l 2 (regP [0] (atRound Q (3 + d))) (tc tE *> [S0]^^G *> older r) -[tm]->* ready l ([S0]^^(N.to_nat z - 3 * d) *> left ms r).
Proof.
  induction i as [|i (z & ms & Len & F & IH)]; intro Q.
  - exists (N.of_nat (3 * e + 20)), (@nil N). split; [reflexivity|]. split; [repeat constructor|]. unfold Q. rewrite Nat.add_0_r. intros d G Hd Hr l r.
    pose proof (small_life (2 + d) q P1 e G g ltac:(lia) Hq HP HE ltac:(change (S (2 + d)) with (3 + d); lia) l r) as R.
    replace (3 * e + (26 - 3 * (2 + d))) with (N.to_nat (N.of_nat (3 * e + 20)) - 3 * d) in R by lia. exact R.
  - set (Q' := q + i) in *. replace Q with (S Q') in * by (unfold Q, Q'; lia). exists (6 * LpN (S Q'))%N, (z :: ms).
    split; [cbn [length]; lia|]. split.
    { constructor; [right; exists (S Q'); unfold Q'; split; [lia|reflexivity]|]. refine (Forall_impl _ _ F). intros y [Y|(j & J & Y)]; [left; exact Y|right; exists j; split; [lia|exact Y]]. }
    intros d G Hd HG l r. destruct (fresh_word Q' ltac:(lia)) as (_ & _ & L0 & _). pose proof (word_bounds.cellsW_le (word_block.wFresh Q')) as C0. rewrite L0 in C0.
    pose proof (grow_i i) as Gr. fold Q' in Gr. pose proof (proj1 HE) as B. pose proof (LpN_eq (S Q')) as E6. assert (LS : Lp (S Q') = 4 * Lp Q' + 1) by reflexivity. specialize (IH 0). change (3 + 0) with 3 in IH. rewrite <- fresh_blk, Nat.sub_0_r in IH.
    refine (progress_evstep _ _ _ (drops false tE Q' d G (N.to_nat (6 * LpN (S Q')) - 3 * d) (fun r => older r) (fun r => [S0]^^(N.to_nat z) *> left ms r) (or_introl eq_refl) _ Hd _ _ _ l r)).
    + lia.
    + lia.
    + unfold Q' in *. lia.
    + intros G' EG. apply IH; lia.
Qed.
(* The same as the life of the word. *)
Lemma rung_life i : let Q := q + i in exists z ms, length ms = i /\ Forall (rungGap i) (z :: ms) /\ forall d g1 Y, d <= 1 ->
  Tp :: T1 :: Y = regP [0] (atRound Q (2 + d)) -> g1 + rl (Tp :: T1 :: Y) + 8 * Lp q = e + 8 * Lp Q + 4 * Q + (12 - 3 * d) ->
  OneLife Y (fun r => [S0]^^g1 *> older r) (fun r => left ms r) (N.to_nat z - 3 * d).
Proof.
  intro Q. destruct (deep_life i) as (z & ms & Len & F & Run). exists z, ms. split; [exact Len|]. split; [exact F|]. intros d g1 Y Hd EY Hg1. fold Q in Run.
  rewrite EY, (rl_regP [0] _ eq_refl), blk_len in Hg1. cbn [hc] in Hg1. pose proof (grow_i i) as Gr. fold Q in Gr. pose proof (proj1 HE) as B.
  pose proof (word_bounds.cellsW_le (atRound Q (3 + d))) as C1. rewrite blk_len in C1.
  refine (woken false tE Q d Y tE g1 _ (fun r => older r) _ (or_introl eq_refl) Hd _ (f_equal2 pair (eq_sym EY) eq_refl) _ _); [unfold Q; lia|unfold Q in *; lia|].
  intros G' EG l r. apply (Run d G' Hd). lia.
Qed.
End Ladder.
(* The short word has top level z and requires need cells. If the
   descent reaches w, the available room there is g + 8 Lp(w) - need. *)
Definition onRung z w (g need:N) : Prop :=
  let e := (g+8*LpN w-need)%N in
  2<=w<=z /\ bandR w (N.to_nat e) /\ (g+8*LpN w=e+need)%N.
