(* The register that wakes at the end of a level, its gap and its word, for both parities. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_behind_parent counter_last_visit counter_start counter_stop counter_visit counter_visit_gap gap_child_numbers gap_level_ratio
 level_death list_read machine_rules register_climb register_end register_head register_jump register_late register_round register_state row_gaps
 size_level sweep_round tape_walk token_formula wake_frozen walk_left_end word_value pair_first.
From L3 Require Import counter_level counter_levels counter_pass frozen_word row_visit wake_level_end register_size.
Import ListNotations.

Module level_gaps.
Import gap_child_numbers gap_level_ratio size_level counter_levels frozen_word wake_level_count counter_stop.
Local Open Scope Z_scope.
Notation gE m := (gOf (S m + 2)).
Notation hE m := (hOf (S m + 2)).
Notation IE m := (stopV (S m) - (gE m - Z.of_N (usualNeed (P0K (S m + 2)) (P0K (S m + 2)))))%Z.
(* The gap that the frozen register leaves for the left end, and the value that the left end starts there. *)
Notation gapC m := (ClE (S m) + gE m + 4 * IE m - 1)%Z.
Notation childV m := (landingAt (S m) (gapC m)).
(* The blanks that the register of an odd height leaves at the pinch. *)
Definition aEBN m := Z.to_N (levelTime (S m) + 3 * (childV m + 4 * p4 (qE m)) + 10).
Definition eb_seq m (Em : Nat.even m = false) :=
  child_room (S m) (proj2 (even_S m Em)) (proj1 (even_S m Em)).
Definition seq_ratio m := level_ratio (S m) (le_n_S 0 m (Nat.le_0_l m)).
End level_gaps.

Module level_wake.
Import list_read token_formula register_state register_cells level_gaps gap_level_ratio register_end machine_rules sweep_round register_round
 register_climb child_behind_parent size_level counter_levels counter_last_visit frozen_word row_gaps contact_child_words wake_level_count
 level_death register_head register_jump wake_level_end tape_walk counter_visit_gap gap_child_numbers register_late counter_level counter_visit
 raw_register counter_level_numbers contact_child_words train_left.
Local Open Scope Z_scope.
(* THE WOKEN REGISTER. At both parities the register of the stop wakes behind the frozen word, passes the marker and
   comes to this state in front of the list of the level. Where the level folds its value stays positive in the last gap and
   it goes on; where the level has a child the gap is too wide and it freezes. *)
Definition sEA (m : nat) : sst := (K1, [], S (qE m), 4 * IE m + 28 - hE m).
Notation GE m :=
  (Z.to_nat (hE m - (4 * IE m + 12 * Z.of_nat (lp (S m)) + 68)) - frozen_first_round.hcost (qE m))%nat.
Notation WcE m := (blk (qE m - 1) (Lp (qE m - 1) - 4)).
Notation scE m := ((K1, [0%nat], (qE m - 1)%nat, Ew (WcE m) - Z.of_nat (GE m)) : sst).
(* The word of the child's register is the one that wakes in fzB (qE m). *)
Lemma wc_rep m : exists x, Rep (scE m) x (N.of_nat (GE m)) /\ (clS (scE m) x <= 9 * qE m + 20)%nat /\
  forall l n r, cfgS (scE m) x l n r = cfgR l n (regP [0%nat] (blk (qE m - 1) (Lp (qE m - 1) - 4))) (tc t1 *> r).
Proof.
  assert (HL : length (WcE m) = (qE m - 1)%nat) by apply blk_len. pose proof (word_value.Lp_ge5 (qE m - 1) ltac:(lia)) as L5.
  pose proof (word_bounds.cellsW_le (WcE m)) as Cw. rewrite HL in Cw.
  destruct (ew_blk (qE m - 1) (Lp (qE m - 1) - 4) ltac:(lia)) as [_ V].
  destruct (of_letters K1 [0%nat] (qE m - 1) (Ew (WcE m) - Z.of_nat (GE m)) (WcE m) (N.of_nat (GE m))) as (x & R & C & M).
  { split; [intro E; rewrite E in HL; cbn [length] in HL; lia|]. split; [exact HL|]. split; [reflexivity|]. unfold Eh. cbn [hv]. lia. }
  { pose proof (Lp_ge (qE m - 1)). lia. }
  exists x. split; [exact R|]. split.
  - rewrite M, cl_P, HL by (discriminate || reflexivity). cbn [hc kT tlen tc length]. lia.
  - intros l n r. rewrite C, cfgK_P by discriminate. reflexivity.
Qed.
(* The last register of an odd height leaves this for the left end: a gap,
   and a frozen word in front of the room of the child. *)
Definition leftC m (r : side) : Q * tape :=
  walk_left_end.Barr0 (counter_word.retS (pinchK m) ([S0]^^(Z.to_nat (gapC m)) *>
    fzB (qE m) (tc t1 *> [S0]^^(frozen_first_round.hcost (qE m)) *> [S0]^^(GE m) *> r))).
(* The cells of the tape up to the list, with the register and the gap in front of it. *)
Definition wakeCost m := ClE (S m) + gE m + hE m + 4 * Z.of_nat (S (qE m)) - 23.
(* The machine at the front of the list when the last pair has gone. No token is left that could start a register, so the first gap is read by the left
   end itself (list_read.last_return), and its count is needed exactly. The gaps gs behind the second one only wait. *)
Definition listOver m (gs : list N) (r : side) cf := let ka := (S m + 2)%nat in let i := (listEnd ka - 2)%nat in
  cf -[tm]->* row_visit.ready (list_read.leftFrom ka (listEnd ka) (Lres m)) ([S0]^^(Z.to_nat (tok1 ka i - 2)) *> trailR (Z.to_N (tokJ ka i 2 - 2) :: gs) r).
Theorem wake_join m gs r cf : listOver m gs r cf ->
  exists U t G, Rep (sEA m) U G /\
    Z.of_nat (t + clS (sEA m) U) + Z.of_N G = wakeCost m /\
    progress tm cf (cfgS (sEA m) U (Lpin m) t ([S0]^^(N.to_nat G) *> trailR gs r)).
Proof.
  intro Start. unfold listOver in Start. set (ka := (S m + 2)%nat) in *. set (P0 := P0K ka) in *. set (j := listEnd ka) in *.
  assert (Hm : (1 <= S m)%nat) by lia. assert (Hk : (3 <= ka)%nat) by (unfold ka; lia).
  destruct (level_ratio (S m) Hm) as (Q0 & (G1 & _) & G2 & (G3 & G3') & (G4 & _) & _). fold ka P0 in G1, G2, G3, G3', G4.
  pose proof (P0K_real (S m) Hm) as EP. fold ka P0 in EP. pose proof (need_real ka Hk) as ENf. fold P0 in ENf.
  set (Y := counter_last_visit.stopY (S m)) in *. pose proof (lev_pa (S m)) as Pa. pose proof (P4_big (S m)) as PL.
  pose proof (counter_last_visit.stop_range (S m) Hm) as YR. pose proof (counter_last_visit.stop_mod (S m) Hm) as Y4. fold Y in YR, Y4.
  pose proof (counter_visit_gap.GK_room (S m) Hm j 0 ltac:(unfold j, ka; lia)) as Cap. change (16 ^ Z.of_nat 0) with 1 in Cap. fold ka in Cap.
  destruct (GK_mod4 (S m) j Hm) as [g4 GK4]. fold ka in GK4.
  set (p := lp (S m)) in *. set (P := p4 p) in *. set (q1 := (4 * p + 11)%nat) in *.
  assert (YR' : 145 * (P * P) <= Y <= 3200 * (P * P)) by (pose proof (Z.square_nonneg P) as H0; clear - YR H0; destruct (Nat.even (S m)); lia). clear YR.
  assert (XX : Z.of_nat p < P) by (pose proof (pow4_lin p); unfold P; lia).
  assert (PP : 1000000 * P <= P * P) by (apply Z.mul_le_mono_nonneg_r; clear - PL; lia).
  (* the gap in front of the word and the gap behind it *)
  pose proof (GK_low ka Hk j) as Low.
  set (x := Z.to_nat (gOf ka - Z.of_N (usualNeed P0 P0))). assert (Ex : Z.of_nat x = gOf ka - Z.of_N (usualNeed P0 P0)) by (unfold x; clear - G1; lia). rewrite <- Ex in G2, G3, G3'.
  set (h := Z.to_nat (hOf ka)). assert (Eh : Z.of_nat h = hOf ka) by (unfold h; clear - G4 Q0; lia). set (rr := trailR gs r).
  cbn [trailR] in Start. rewrite Z_N_nat in Start. change (Z.to_nat (tokJ ka (j - 2) 2 - 2)) with h in Start. fold rr in Start.
  replace (Z.to_nat (tok1 ka (j - 2) - 2)) with (2 * Z.to_nat (GK ka j) + 9 * P0 + 25 + (N.to_nat (wakeNeed P0 P0) + x))%nat in Start
    by (pose proof (eq_refl : gOf ka = tok1 ka (j - 2) - 2 * GK ka j - 9 * Z.of_nat P0 - 27); clear - H Ex ENf G1 Low; lia).
  assert (Eg : Z.of_nat (lastRow ka) = 3 * GK ka j + 18 * Z.of_nat p + 56) by (rewrite (lastRow_val ka Hk); fold P0 j; rewrite EP; clear; lia).
  pose proof (register_size.Lp_Z (2 * p + 3)) as L. replace (S (2 * p + 3)) with (2 * p + 4)%nat in L by (clear; lia).
  assert (P5 : p4 (2 * p + 5) = 1024 * (P * P)) by (exact (double_power p 5)). assert (P6 : p4 (S (2 * p + 5)) = 4096 * (P * P)) by (rewrite fourS, P5; ring).
  pose proof (double_power p 4) as P4. fold P in P4. change (p4 4) with 256 in P4.
  (* the row of the stop is a register; it wakes the word, reads its train and passes the marker *)
  destruct (counter_last_visit.stop_pass (S m) Hm) as (Row & _). fold p Y in Row.
  destruct (fall_early_word.row_rep (2 * p + 5) 1 _ _ _ (lastRow ka) ltac:(clear; lia) (le_n 1) Row ltac:(clear - Eg; lia)) as (x0 & n & g0 & Rx0 & _ & Cn & R0). cbn [repeat] in *.
  match type of Rx0 with Rep (_, _, _, ?v) _ _ => set (I0 := v) in * end.
  assert (E0 : I0 = 4096 * (P * P) - 4 - 2 * Y - Z.of_nat (lastRow ka)) by (unfold I0; rewrite (double_power p 6), P6; fold P; change (p4 6) with 4096; clear; lia). clearbody I0.
  set (I := 4 * Y + 6 * GK ka j + 36 * Z.of_nat p + 118 - 2 * p4 (2 * p + 4)).
  assert (EI : I = 4 * (1 + Z.of_nat 1) * p4 (2 * p + 5) - 2 * I0 - 4 - Z.of_nat (6 * Lp (2 * p + 3))) by (unfold I; rewrite E0, P5, Eg; fold P; clear - L P4; lia).
  assert (B0 : bres I0 = 0%nat) by (unfold bres; rewrite E0, Eg, GK4; clear - Y4 Pa; lia).
  destruct (wake_frozen.wakes_frozen [0%nat] (2 * p + 5) I0 (2 * p + 3) x eq_refl ltac:(clear; lia) ltac:(clear; lia)
    ltac:(rewrite B0; unfold whole; cbn [length frozen_contact.need]; rewrite P6, E0, Eg; clear - YR' Cap PL PP XX; lia)
    ltac:(rewrite B0; unfold whole; cbn [length]; rewrite P5, P6, E0; clear - YR' PL PP; lia) x0 _ Rx0) as (y & G2' & k1 & Ry & _ & R1).
  cbn [length] in Ry, R1. change (1 + (2 * p + 5))%nat with (S (2 * p + 5)) in Ry, R1. rewrite <- EI in Ry, R1. rewrite Nat2N.id in R1.
  assert (EV : 16 * absI I (dtsN (2 * p + 3)) + 16 - Z.of_nat x = stopV (S m) - Z.of_nat x) by reflexivity.
  destruct (reads_stop (2 * p + 3) (S (2 * p + 5)) I x h) as (len & Step); replace (2 + (S (2 * p + 5) + (2 * p + 3)))%nat with q1 in * by (unfold q1; clear; lia);
    rewrite ?EV; [unfold bres; rewrite EI, E0, P5; clear - Y4 Eg GK4 Pa L P4; lia|clear - Q0 G2 G3 G3' G4 Eh Ex; lia..|].
  rewrite EV, Ex, Eh in Step. change (K1, [], S q1, _) with (sEA m) in Step. destruct (proj2 (proj2 Step y G2' Ry)) as (U & G & t & RU & R2).
  exists U, (t + (k1 + n))%nat, G. split; [exact RU|].
  assert (Run : forall l r, cfgS (KE, [0%nat], (2 * p + 5)%nat, I0) x0 l n ([S0]^^g0 *> fzB (2 * p + 3) ([S0]^^(N.to_nat (wakeNeed (2 * p + 3) (2 * p + 3)) + x) *> mk6 *> [S0]^^h *> r)) -[tm]->+
      cfgS (sEA m) U l (t + (k1 + n)) ([S0]^^(N.to_nat G) *> r)) by (intros l r1; exact (progress_evstep_trans _ _ _ _ (R1 l n _) (R2 l _ r1))).
  split.
  { pose proof (run_cells _ _ _ _ _ _ _ _ _ _ _ _ (word_app _ _ _ _ (word_fzB (2 * p + 3) _) (word_mark h)) word_id (fun l r => progress_evstep _ _ _ (Run l r))) as Q.
    change (clS (KE, [0%nat], (2 * p + 5)%nat, I0) x0) with (rl (enc (2 :: fst x0)%nat) + tlen tE)%nat in Cn, Q.
    change (clS _ U) with (rl (enc (2 :: fst U)%nat) + tlen t1)%nat in *. rewrite <- EP, frozen_word.fzcl_eq in Q.
    pose proof (fz_cells P0) as FC. destruct (size_level.P0K_words ka ltac:(lia)) as (_ & K2 & _). fold P0 in K2.
    unfold wakeCost, ClE, KspE. fold q1 p ka j. clear - Q Cn Ex Eh Eg EP FC K2 ENf Pa. lia. }
  eapply evstep_progress_trans; [exact Start|]. eapply progress_evstep_trans; [exact (last_return ka (stopStack (S m) (seqA m)) _ _ Hk)|].
  fold P0. rewrite EP. exact (progress_evstep _ _ _ (evstep_progress_trans _ _ _ _ (R0 _ _) (Run _ _))).
Qed.
Theorem EB_join m gs r cf : Nat.even m = false -> listOver m gs r cf -> progress tm cf (leftC m (trailR gs r)).
Proof.
  intros Em HI. destruct (even_S m Em) as [He Hm].
  destruct (eb_seq m Em) as (Cost & _). destruct (seq_ratio m) as (Q0 & (G1 & _) & _ & (G3 & _) & _ & Room).
  rewrite He in Room. pose proof (hcost_le4 (qE m)) as Hc.
  destruct (wake_join m gs r cf HI) as (U & t & G & Rp & Count & Run). pose proof (reading_step.rep_floor _ _ _ _ _ _ Rp) as Fl. cbn [length] in Fl.
  pose proof (end_Tthr (S m) ltac:(lia)) as Need.
  unfold wakeCost in Count.
  set (rr := trailR gs r) in *. set (h := hE m) in *. set (I := IE m) in *. set (need := 4 * I + 12 * Z.of_nat (lp (S m)) + 68) in *.
  assert (Over : need + Z.of_nat (frozen_first_round.hcost (qE m)) <= h) by (unfold need; clear - Q0 Room Hc; lia).
  assert (Paid : - endNeed (K1, [], S (qE m), 4 * I + 28 - h) = h - need) by (unfold endNeed; clear - Need; lia).
  destruct (own_end K1 [] (S (qE m)) (4 * I + 28 - h) U G ltac:(lia) Rp ltac:(clear - Fl Q0 Room; lia) ltac:(clear - Paid Over; lia) (Lpin m) t rr) as (X & RF & CX).
  eapply progress_trans; [exact Run|]. eapply progress_trans; [exact RF|].
  rewrite Paid. unfold endTail, leftBy, register_end.freeze_tape. cbn [length isV kT]. replace (S (S (S (qE m) - 2)) - 1)%nat with (qE m) by lia.
  assert (F1 : 1 <= FF (2 * lp (S m) + 4)) by (pose proof (four_pos (2 * lp (S m) + 4 + 2)); unfold FF; lia).
  assert (EX : X = Z.to_nat (gapC m)).
  { unfold clS, sEA, endGap in Count, CX. cbn [kindS tofs length] in Count, CX. fold I in Cost. fold I. clear - Count CX Cost F1 G1. lia. }
  rewrite EX, <- row_visit.ready_zeros.
  pose proof (counter_word.back (pinchK m) (Z.to_nat (gapC m))
    (fzB (qE m) ([S1] *> [S0]^^(Z.to_nat (h - need)) *> rr))) as W. unfold leftC.
  assert (EH : Z.to_nat (h - need) = (frozen_first_round.hcost (qE m) + GE m)%nat) by (fold h I need; clear - Over; lia).
  rewrite EH, register_jump.zeros_add in W |- *. exact W.
Qed.
Theorem eb_far m : Nat.even m = false ->
  let p' := lp (S (S m)) in exists Fb, Z.of_N (aEBN m) = turnPrice m + Z.of_N Fb /\
  p4 p' <= Z.of_N Fb /\ Z.of_N Fb mod 4 = 1 /\
  Z.of_N Fb + p4 (S (qE m)) + p4 p' * p4 p' <= counter_visit.visitV (S (S m)) 0 + 4.
Proof.
  intros Em p'. exists (Z.to_N (Z.of_N (aEBN m) - turnPrice m)). unfold aEBN.
  pose proof (proj1 (level_time (S m) ltac:(lia))) as T. pose proof (Z.square_nonneg (child_behind_parent.FF (2 * lp (S m) + 4))) as T0.
  destruct (eb_seq m Em) as (_ & LM & L). cbv zeta in LM, L.
  destruct (even_S m Em) as [He Hm].
  pose proof (counter_level_numbers.lev_pa (S m)) as Pa. destruct (base_room (S m) ltac:(lia)) as [_ A5].
  destruct (counter_start.EV0_bd (S (S m)) ltac:(lia)) as [EB _].
  fold p' in EB. assert (Ep : S p' = qE m) by (unfold p'; rewrite (lp_S (S m)); lia).
  pose proof (register_size.LpN_Z p') as EL. fold (LN_ p') in EL. rewrite Ep in EL.
  pose proof (register_size.pow4_lin p') as PL.
  assert (E4 : p4 (qE m) = 4 * p4 p') by (rewrite <- Ep, fourS; reflexivity).
  pose proof (counter_visit.Q_big (S (S m))) as Qb. fold p' in Qb.
  rewrite fourS.
  pose proof (turn_val m) as TV. cbv zeta in TV. rewrite aL_S in TV. fold p' in TV. lia.
Qed.
Definition base n := p4 (lp (S (S n))).
(* All that the start of a line asks of the gap which the death leaves. *)
Definition last_gap n (gd:nat) : Prop :=
 Z.of_nat gd mod 4=2 /\ Z.of_nat gd<=140000*(base n*base n)*base n.
Lemma facts n :
 let t := lp (S (S n)) in let x := base n in
 1000000<=x /\ 3*Z.of_nat t+1<=x /\
 P0K (S (S n)+2)=(2*t+3)%nat /\ S (qE n)=(t+2)%nat.
Proof.
 intros t x.
 split; [apply (P4_big (S (S n)))|].
 split;[apply register_size.pow4_lin|].
 split;[apply (P0K_real (S (S n)) ltac:(lia))|unfold t;rewrite (lp_S (S n));lia].
Qed.
Local Open Scope nat_scope.
Lemma wide_square P q : P+P+6<=q -> (4096*(p4 P*p4 P)<=p4 q)%Z.
Proof. intro H. pose proof (compare_p4 _ _ H) as V. rewrite !p4plus in V. change (p4 6) with 4096%Z in V. lia. Qed.
End level_wake.
