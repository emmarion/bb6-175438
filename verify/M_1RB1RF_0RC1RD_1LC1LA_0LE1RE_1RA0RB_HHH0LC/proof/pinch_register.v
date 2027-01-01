(* The register that the left end starts at a pinch: its value, its margin and the gap that it leaves. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool List NArith ZArith Lia.
From L3 Require level_death margin_law margin_range.
From L3 Require counter_last_visit.
From L3 Require Import counter_level counter_levels counter_pass counter_step row_visit wake_level_end.
Import register_late counter_stop counter_levels child_behind_parent register_late counter_last_visit wake_level_count machine_rules
 counter_level_numbers counter_visit register_round tape_walk level_death counter_level register_state register_end walk_left_end counter_word
 size_level size_costs counter_visit_gap list_read token_formula wake_level_end margin_law margin_range register_size.
Local Open Scope Z_scope.
(* The left end answers a blanks and a marker with a new register, in
   front of whatever stands behind. *)
Theorem child_rep m a X : Nat.even m = false -> FF (2 * lp (S m) + 4) <= a + 2 ->
  let s := (K1, [0%nat], qE m, landingAt (S m) a) in exists W n G, raw_register.Rep s W G /\
    Z.of_nat (n + raw_register.clS s W + N.to_nat G) =
      levelTime (S m) - landingAt (S m) a + 4 * Z.of_nat (qE m) + 4 - p4 (S (qE m)) /\
    Barr0 (retS (pinchK m) ([S0]^^(Z.to_nat a) *> mk6 *> X)) -[tm]->+
    raw_register.cfgS s W (register_view.pile (pinchK m)) n ([S0]^^(N.to_nat G) *> mk6 *> X).
Proof.
  intros Ew F0 s0.
  destruct (level_short (S m) ltac:(lia) _ _ (seq_runs m) (a + 2) (proj1 (even_S m Ew)) F0 O X) as (C & (x & G & n & Rx & _ & Cn & At) & R).
  rewrite Z.add_simpl_r in R.
  assert (EP : S (lp (S (S m))) = qE m) by (rewrite (register_late.lp_S (S m)); lia).
  rewrite EP in Rx, Cn, At. rewrite At in R.
  assert (EV : landingAt (S m) a = levelTime (S m) + readY (S (S m)) - (a + 2) - p4 (S (qE m)) - 2) by reflexivity.
  match type of Rx with raw_register.Rep (raw_register.priced _ _ ?y) _ _ => assert (EI : y - 2 - register_size.p4 (S (qE m)) = landingAt (S m) a) by lia end.
  unfold raw_register.priced in *. rewrite EI in *. exists x, n, G. split; [exact Rx|]. split; [|exact R]. change (raw_register.clS s0 x) with (raw_register.clS (K1, [1%nat], qE m, landingAt (S m) a) x).
  lia.
Qed.
Definition lastTok m := tok1 (S m + 2) (listEnd (S m + 2) - 1).
(* The token before the final gap, in the square B of 4^p: 15 times the token is 11*2^21*B^2 up to terms that are
   small against B^2, and all terms but one are 0 modulo 4. *)
Theorem last_token m : let B := p4 (lp (S m)) * p4 (lp (S m)) in
  1024000 * B <= lastTok m /\ lastTok m <= 4194304 * (B * B) /\ lastTok m mod 4 = 3.
Proof.
  assert (Hm : (1 <= S m)%nat) by lia. unfold lastTok. set (i := (listEnd (S m + 2) - 1)%nat). pose proof (list_read.list_long (S m + 2) ltac:(lia)) as LL.
  pose proof (counter_visit_gap.GK_room (S m) Hm i 1 ltac:(unfold i; lia)) as R. change (16 ^ Z.of_nat 1) with 16 in R. destruct (GK_mod4 (S m) i Hm) as [z Z0].
  pose proof (lev_pa (S m)) as Pa. pose proof (lev_am (S m)) as Am. pose proof (P4_big (S m)) as PL. pose proof (pow4_lin (lp (S m))) as XP.
  pose proof (tok1_15 (S m + 2) i) as T. cbv zeta in T. rewrite (FF_pK (S m + 2)), (A_real (S m) Hm) in T. unfold pK in T. set (K := price_at _ i) in T.
  assert (EK : K = 29 * GK (S m + 2) i + 2 * dK (S m + 2) - 3 * Z.of_nat (P0K (S m + 2)) - 11) by reflexivity. clearbody K.
  assert (Ed : dK (S m + 2) = 480 * p4 (lp (S m)) + 6060 * aL (S m) + 2004) by (unfold dK; rewrite (A_real (S m) Hm), (uK_real (S m) Hm); lia).
  rewrite Ed in *. rewrite (P0K_real (S m) Hm) in *.
  assert (G0 : 0 <= GK (S m + 2) i) by (pose proof (GK_low (S m + 2) ltac:(lia) i); lia). clearbody i. revert R Z0 Pa Am PL XP T EK. generalize (p4 (lp (S m))) (GK (S m + 2) i) G0 (tok1 (S m + 2) i). clear.
  intros P G t G0 R Z0 Pa Am PL XP T EK. set (S := P * P) in *. assert (1000000 * P <= S) by (apply Z.mul_le_mono_nonneg_r; lia). assert (0 <= 2 * K <= 1024 * S) by lia.
  pose proof (Z.mul_le_mono_nonneg_l (2 * K) (1024 * S) S ltac:(lia) ltac:(lia)). pose proof (Z.mul_nonneg_nonneg S K ltac:(lia) ltac:(lia)).
  assert (1000000 * S <= S * S) by (apply Z.mul_le_mono_nonneg_r; lia). split; [lia|]. split; lia.
Qed.
(* The pinch, the fold and the line start with one bound on the cells passed so far. The rear only needs that it lies
   below the altitude of a row. *)
Definition startCap m : Z := 4096 * p4 (PK (S m + 2)).
(* THE PINCH. The row of the stop ends in front of the last token. A marker comes back, and behind it a train and a gap that can be read. The left
   end starts the next register in front of this train, in the middle third of its range. *)
Theorem pinch_law m r : let k := (S m + 2)%nat in Nat.odd m = true -> exists h b s W n G,
  ranged (PK k) (N.of_nat h) /\ register_residue.rN (N.of_nat h) = 1%nat /\ margin_law.margin margin_rate.entry (p4 (PK k)) K1 1 (PK k + 3) b s /\
  raw_register.Rep s W G /\ Z.of_nat (n + raw_register.clS s W + N.to_nat G) <= startCap m /\
  row_visit.ready (Lres m) ([S0]^^(Z.to_nat (lastTok m - 2)) *> r) -[tm]->+ raw_register.cfgS s W (Lpin m) n ([S0]^^(N.to_nat G) *> train_left.train train_left.Short (P0K k + 2) h r).
Proof.
  intros k Ho. destruct (n_ev m Ho) as [_ He]. assert (Em : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  pose proof (proj1 (KspE_bounds (S m) ltac:(lia))) as K0. unfold KspE in K0. pose proof (lastA_cap (S m) ltac:(lia)) as A3.
  pose proof (lev_pa (S m)) as Pa. pose proof (lev_am (S m)) as Am. pose proof (P4_big (S m)) as PL. destruct (last_token m) as (T1 & T2 & T4).
  pose proof (stop_range (S m) ltac:(lia)) as Y. rewrite He in Y. pose proof (stop_mod (S m) ltac:(lia)) as Y4.
  destruct (size_unit m) as (Qe & D). fold k in Qe, D. pose proof (P0K_real (S m) ltac:(lia)) as Kp. fold k in Kp.
  pose proof (proj2 (level_time (S m) ltac:(lia))) as Tm. rewrite counter_step_price.FF_P4, Z.pow_2_r in Tm. set (X0 := p4 (PK k)) in *. set (p := lp (S m)) in *. set (B := p4 p * p4 p) in *.
  assert (Q : p4 (2 * p + 6) = 4096 * B) by exact (double_power p 6).
  assert (PP : 1000000 * p4 p <= B) by (apply Z.mul_le_mono_nonneg_r; lia).
  pose proof (pow4_lin p) as XP.
  pose proof (register_size.Lp_Z (2 * p + 4)) as L. replace (S (2 * p + 4)) with (2 * p + 5)%nat in L by lia. rewrite (double_power p 5) in L. fold B in L. change (p4 5) with 1024 in L.
  pose proof (proj1 (stop_pass (S m) ltac:(lia))) as Row. fold p in Row. rewrite Q in Row.
  assert (X1 : X0 = 65536 * (B * B)).
  { unfold X0. replace (PK k) with (2 * p + 4 + (2 * p + 4))%nat by (unfold PK; lia). rewrite p4plus, (double_power p 4). fold B. change (p4 4) with 256. ring. }
  assert (SS : 1000000 * B <= B * B) by (clear - PP XP; apply Z.mul_le_mono_nonneg_r; lia).
  set (X := Z.to_nat (lastTok m - 2)). assert (EX : Z.of_nat X = lastTok m - 2) by (unfold X; lia). clearbody X.
  assert (F1 : p4 (S (2 * p + 5)) = 4096 * B) by (rewrite <- Q; f_equal; lia).
  set (s0 := (KE, [0%nat], (2 * p + 5)%nat, 2 * (4096 * B) - 4 - 2 * stopY (S m) - Z.of_nat 1 * p4 (S (2 * p + 5)) - Z.of_nat X)).
  assert (Need : - endNeed s0 = lastTok m + 2 * stopY (S m) - 2 * (4096 * B) - 8 * Z.of_nat (Lp (2 * p + 4)) - 6)
    by (unfold endNeed, s0; replace (2 * p + 5 - 1)%nat with (2 * p + 4)%nat by lia; lia).
  destruct (list_read.row_ends (2 * p + 5) 1 _ _ _ X ltac:(lia) (le_n 1) Row ltac:(lia) ltac:(cbn [repeat]; fold s0; lia)) as (a & Ya & End). cbn [repeat] in End. fold s0 in End.
  set (h := Z.to_nat (- endNeed s0)) in *.
  assert (Ba : Z.of_nat a <= 3 * (4096 * B)) by lia.
  destruct (landing_law (S m) ltac:(lia) (Z.of_nat a)) as (_ & A & N). fold p in N, A. rewrite D in N. rewrite counter_step_price.FF_P4 in A, N. fold B in A, N.
  destruct (child_rep m (Z.of_nat a) (train_left.openTrain train_left.Short (P0K k + 2 - 1) h r) Em) as (W & n & G & HR & EC & Run).
  - fold p. rewrite counter_step_price.FF_P4. fold B. lia.
  - set (I := landingAt (S m) (Z.of_nat a)) in *. fold p in EC. rewrite D in EC.
    exists h, (register_state.bres I), (K1, [0%nat], qE m, I), W, n, G. split; [unfold ranged, h; fold X0; lia|]. split; [unfold register_residue.rN, h; lia|]. split.
    { fold p. rewrite Qe. pose proof (p4plus 3 (PK k)) as U3. pose proof (p4plus 4 (PK k)) as U4. fold X0 in U3, U4. change (p4 3) with 64 in U3. change (p4 4) with 256 in U4. change (S (3 + PK k)) with (4 + PK k)%nat in *.
      rewrite (Nat.add_comm (PK k) 3). apply (margin_rate.born _ _ K1 [0%nat] _ _ (64 * X0)); [split; discriminate| |]; unfold Mg, zl, margin_rate.entry; change (S (3 + PK k)) with (4 + PK k)%nat; rewrite ?U3, ?U4; clear - N Ba SS X1 XP PP;
       [|change (margin_rate.keep K1 X0) with (32 * X0)]; lia. }
    split; [exact HR|]. split; [unfold startCap; fold k X0 p; rewrite EC; clear - N Ba SS X1 XP PP Tm; lia|].
    rewrite train_left.open_train, Nat2Z.id in Run by (clear - Kp; lia). eapply progress_trans; [exact (End _ r)|]. unfold s0. rewrite end_train by (clear; lia).
    replace (2 * p + 5)%nat with (P0K k + 2)%nat by (clear - Kp; lia). eapply progress_trans; [|exact Run]. exact (walk_left_end.leftend_ret_frame (level_death.pinchK m) _).
Qed.
