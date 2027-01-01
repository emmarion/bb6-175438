(* The table of an early level with its two columns, and the step that makes the next table from it. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require child_behind_parent child_lives fall_early fall_early_value machine_rules price_register register_climb register_cost register_jump
 register_late register_marker_climb register_round register_view size_costs start_step sweep_round sweep_tape tape_runs tape_walk train_left
 walk_left_end word_cell_count word_value.
From L3 Require Import row_gaps row_visit visit_landing counter_pass size_early register_size.

Module counter_seed.
Import register_late register_climb start_step machine_rules sweep_round register_round tape_walk tape_runs register_view walk_left_end counter_word
 counter_cycle counter_pass.
Definition lmL (Tk : list N) : list run := (S0, 2%N) :: (S1, 2%N) :: stackN Tk ++ stackN KA.
Definition DgF (P : nat) : list nat := (2 :: 0 :: dg (word_block.wFresh P) ++ [0])%nat.
Definition memW (P : nat) : list run := regR (enc (DgF P)) t1.
Definition seedInput (Tk : list N) (gap : N) :=
  let RR := retV KA_head (retV Tk [(S0,gap)]) in
  lm_out [] 156 tape_walk.XP t1 ((S0,(tB-220)%N)::pushm S1 6 RR).
Lemma seed_input Tk gap r :
  denoteAt (seedInput Tk gap) 0inf r =
  Barr0 (retS Tk ([S0]^^(N.to_nat gap) *> r)).
Proof.
  unfold seedInput, Barr0. rewrite lm_out_display. cbn [den]. rewrite pushm_den, !retV_image. reflexivity.
Qed.
Lemma member_frame P Tk T r :
  denoteAt (C, lmL Tk, S1, memW P ++ T) 0inf r =
  cfgR (pile Tk) 2 (regP [0%nat] (word_block.wFresh P)) (tc t1 *> den T r).
Proof.
  change (denoteAt (C, lmL Tk, S1, memW P ++ T) 0inf r) with
    (denoteAt (lm_out (stackN Tk ++ stackN KA) 2 (enc (DgF P)) t1 T) 0inf r).
  rewrite lm_out_display, stackN_den, <- (app_nil_r (stackN KA)), stackN_den. reflexivity.
Qed.
(* The run never leaves its seed, so any tape v may stand behind it. *)
Lemma run_seed p n start finish gap rest suffix :
  steps OpenEnd n (seedInput start gap) = (C, lmL finish, S1, memW p ++ suffix ++ [(S0,rest)]) ->
  forall G v, (gap <= G)%N ->
  Barr0 (retS start ([S0]^^(N.to_nat G) *> v)) -[tm]->*
  cfgR (pile finish) 2 (regP [0%nat] (word_block.wFresh p)) (tc t1 *> den suffix ([S0]^^(N.to_nat (rest + (G - gap))) *> v)).
Proof.
  intros HW G v HG. pose proof (run_open _ _ _ HW ([S0]^^(N.to_nat (G - gap)) *> v)) as R.
  rewrite seed_input, member_frame, den_app in R. cbn [den] in R. rewrite <- !register_jump.zeros_add in R.
  replace (N.to_nat gap + N.to_nat (G - gap)) with (N.to_nat G) in R by lia. rewrite N2Nat.inj_add. exact R.
Qed.
Section Chk.
Variables (p : nat) (w s : Z) (TkA TkB : list N) (gSB : N) (stepsB stepsA : positive).
Let gA : Z := (AP (S p) + 2 - price w s 1)%Z.
Let gB : Z := (AP p + 2 - tripB p w s 0)%Z.
Theorem seed_runs :
  (0 <= gB)%Z -> (firstRow p w s 0 = Z.of_N gSB)%Z ->
  steps OpenEnd stepsB (seedInput TkA gSB) =
    (C, lmL TkB, S1, memW p ++ [(S0, Z.to_N gB)]) ->
  steps OpenEnd stepsA (seedInput TkB 1) =
    (C, lmL TkA, S1, memW (S p) ++ [(S0, Z.to_N gA); (S1, 6%N); (S0, 1%N)]) ->
  Pair p TkA TkB w s 0.
Proof.
  intros HB Size B A.
  pose proof (run_seed p stepsB TkA TkB gSB (Z.to_N gB) [] B) as RB.
  pose proof (run_seed (S p) stepsA TkB TkA 1 1 [(S0, Z.to_N gA); (S1, 6%N)] A) as RA.
  intros n v. split.
  - intros B0 H0 _. pose proof (RB (N.of_nat n) v ltac:(lia)) as R. cbn [app den] in R. rewrite Nat2N.id in R.
    unfold freshReg. replace (Z.to_nat (AP p + 2 - B0)) with (N.to_nat (Z.to_N gB + (N.of_nat n - gSB)));
      [exact R|unfold B0, gB, firstRow, tripB in *; lia].
  - intro Hn. pose proof (RA (N.of_nat n) v ltac:(lia)) as R. cbn [app den] in R.
    replace (1 + (N.of_nat n - 1))%N with (N.of_nat n) in R by lia. rewrite Nat2N.id, Z_N_nat in R. exact R.
Qed.
End Chk.
(* An early level is its number m and the marks A, B of its two stacks. Its size is a function of m, as the start price and the constant of
   its counter are (register_late). *)
Definition lvSt (m : nat) (A B : list N) : Prop := Pair (lp m) A B (startY m) (landY m) 0.
(* Level m is given by the tail K that both stacks keep and by one time t. The register that reads t meets a marker at the price
   Z = readY m and records the token t + 3 Z + 24, which is the other number of the table. The mark of a token is the token less 2. *)
Definition shifted (m : nat) (t : Z) : Z := t + 3 * readY m + 24.
Definition tokensA (m : nat) (K : list N) (t : Z) : list N := Z.to_N (shifted m t - 2) :: K.
Definition tokensB (m : nat) (K : list N) (t : Z) : list N := size_early.contact_tail_b.tokB1 m :: Z.to_N (t - 2) :: K.
End counter_seed.

Module counter_table.
Import counter_seed size_costs child_behind_parent machine_rules sweep_tape sweep_round register_round register_jump tape_walk register_climb register_view walk_left_end
 word_value(Ew, edg) counter_fall counter_word counter_pass train_left register_marker_climb register_cost counter_cycle register_cost_z contact_tail_b
 register_late row_visit visit_landing.
Local Open Scope Z_scope.
(* A row of x - 2 blanks and a marker in front of the stack K make a register that stands in front of the marker, with M+1 pairs of digits, the price Y and the token T. *)
Definition rowStands (K : list N) (M : nat) (T x Y : Z) : Prop := forall (G : nat) X, exists C, raw_register.stands M Y T C /\
  Barr0 (retS K ([S0]^^(Z.to_nat (x - 2)) *> mk6 *> [S0]^^G *> X)) -[tm]->+ C (pile K) (row_gaps.trailR [N.of_nat G] X).
(* A row of h - 2 blanks in front of the stack K turns to the stop, a register of price A, and a longer row leaves a longer gap there. The row of
   a - 2 blanks that the overflow of the stop leaves gives the gap that leaves Y of the value. *)
Definition turnsAt M q K A Y : Prop := let V := fall_early.exitV q M A in let a := fall_early_value.exitRow q M A in
  forall h, 2 <= h -> 0 <= V - Y + 6 + (h - a) ->
  counter_pass.Turn M (dts q) K A (Z.to_nat (h - 2)) (Z.to_N (V - Y + 6 + (h - a))).
(* Every pair of registers in front of the left end turns like that, and Y is its constant. *)
Theorem pair_turns M q K1 K2 s A : (1 <= q)%nat -> PairAt M q K1 K2 s A 0 -> turnsAt M (S q) K1 A s.
Proof.
  intros Hq W. unfold turnsAt, fall_early_value.exitRow. cbv zeta. intros h H0 Hf.
  assert (L1 : LN_ (S q) = 4 * LN_ q + 1) by (unfold LN_; rewrite word_block.LpN_S; lia).
  replace (_ + (h - _)) with (A + Z.of_nat (Z.to_nat (h - 2)) - s - 6 * LN_ M - 8 * LN_ q - 4) in * by lia.
  exact (pair_turn M q K1 K2 s A 0 _ Hq W ltac:(lia) Hf).
Qed.
(* A table column on a stack K. The input x turns to a stop, and the overflow there leaves a row of a - 2 blanks. That row
   turns to the same stop, and the child reads the register that lands there. Its time T does not depend on x. It reads T itself at the
   price 2 Y - 3, where Y is the constant of the level, and every blank more costs one. *)
Theorem prefix_law p M q K A Y x :
  let V := fall_early.exitV q M A in let a := fall_early_value.exitRow q M A in let T := childToken (2 * p + 4) a (Y - 2) in
  (M + q = 2 * p + 2)%nat -> crosses q M A -> turnsAt M q K A Y -> 2 <= a -> 5 <= Y -> Y + 48 * Z.of_nat p + 160 <= V ->
  (4 <= p)%nat /\ 15 * (Y - 2) < 44 * p4 (S (2 * p + 4)) ->
    3 * (a + 2 * Y) + 2 * FF (2 * p + 4) + 360 * Z.of_nat p + 1400 <= 3 * x ->
  rowStands K (4 * p + 10) T x (T + 2 * Y - 3 - x).
Proof.
  intros V a T EM CX HT A2' HY YV [P4 Y1] Low H R.
  set (P := (2 * p + 4)%nat) in *. set (PE := (2 * p + 5)%nat). set (B := fall_early_value.exitB q M A).
  assert (EPE : (M + q + 3 = PE)%nat) by (unfold PE; clear - EM; lia).
  assert (Ea : a = V + 2 * Z.of_nat PE + B + 12) by (rewrite <- EPE; unfold a, fall_early_value.exitRow, V, B, fall_early_value.exitB; clear; lia).
  pose proof (U16_nonneg P) as U0. pose proof (proj1 (Tthr_range PE)) as Tp0.
  assert (Cost : Z.of_nat (debc P) + U16 P + Tthr PE = 2 * Z.of_N (LpN (S P)) + 8) by (replace PE with (S P) by (unfold P, PE; lia); apply child_cost.room_next; unfold P; lia).
  assert (Room : a + Y + Z.of_nat (debc P) + U16 P + 110 * Z.of_nat p + 340 + Tthr PE <= x).
  { pose proof (FF_LpN P) as L. clear - Cost Low HY L. lia. }
  set (f2 := Z.to_N (V - Y + 6)). set (f1 := Z.to_N (V - Y + 6 + (x - a))).
  assert (Ef2 : Z.of_N f2 = V - Y + 6) by (unfold f2; clear - YV; lia).
  assert (Ef1 : Z.of_N f1 = V - Y + 6 + (x - a)) by (unfold f1; clear - YV Room HY U0 Tp0; lia).
  pose proof (HT x ltac:(clear - Room HY U0 A2' Tp0; lia) ltac:(fold V a; clear - Ef1; lia)) as T1.
  pose proof (HT a A2' ltac:(fold V a; clear - YV; lia)) as T2. fold V a in T1, T2. fold f1 in T1.
  replace (V - Y + 6 + (a - a)) with (V - Y + 6) in T2 by (clear; lia). fold f2 in T2.
  pose proof (fall_early_value.arrives M q A CX) as A2. rewrite EPE in A2. fold V B in A2.
  set (gs := Z.to_nat (Z.of_N f1 - V - fall_early.spill PE)).
  pose proof (fun X => fall_early_value.fresh_row M q A K f1 PE gs X CX EPE ltac:(fold V; unfold gs, fall_early.spill; clear - Ef1 Room U0; lia)) as O1. fold a in O1.
  pose proof (memo_prefix M _ K A _ _ _ H _ _ R T1 O1 T2) as R1. rewrite Str_app_assoc in R1.
  assert (Pass : Z.of_nat gs = Z.of_N f2 - a + x - 6 - V - Tthr PE)
    by (unfold gs, fall_early.spill; clear - Room U0 Ef1 Ef2; lia).
  assert (Hroom : Z.of_nat (debc P) + U16 P + 110 * Z.of_nat p + 340 <= Z.of_nat gs) by (clear - Room Pass Ef2; lia). clearbody gs. clear Room T1 T2 O1 HT.
  replace PE with (S P) in A2,R1 by (unfold P,PE;lia).
  destruct (child_lives.leaves_child P V B _ f2 ltac:(unfold P; lia) A2 ltac:(unfold P; clear - Ef2 YV; lia) ltac:(clear - Ef2 HY; lia)
    ltac:(replace (V + 4 - Z.of_N f2) with (Y - 2) by (clear - Ef2; lia); exact Y1)) as (_ & T6 & Child).
  replace (V + 4 - Z.of_N f2) with (Y - 2) in T6, Child by (clear - Ef2; lia). replace (V + 2 * Z.of_nat (S P) + B + 12) with a in T6, Child by (rewrite Ea; unfold PE, P; clear; lia). fold T in T6, Child.
  assert (EM' : (2 * P + 2 = 4 * p + 10)%nat) by (unfold P; clear; lia). rewrite EM' in Child.
  assert (Pf : child_cost.parentFee P = Z.of_nat (debc P) + U16 P - priceOf (4 * p + 10) 0) by (unfold child_cost.parentFee; rewrite EM'; reflexivity).
  assert (Pr : Z.of_nat gs - child_cost.parentFee P - childPrice P (Y - 2) = priceOf (4 * p + 10) (T + 2 * Y - 3 - x)).
  { rewrite Pf, (priceOf_sub _ (T + 2 * Y - 3 - x)). unfold T, childToken. clear - Pass Cost Ef2. lia. }
  destruct (Child gs ltac:(right; rewrite Pf, size_costs.priceOf_gen; pose proof (size_costs.kapG_le 3 (4 * p + 10)) as Kp; clear - Hroom Kp; lia) (pile K) (mk6 *> [S0]^^H *> R)) as (c & Run & C & St & ->).
  rewrite Pr, priceOf_twice, Z2N.id in St by (clear - T6; lia). exists C. split; [exact St|]. cbn [row_gaps.trailR]. rewrite Nat2N.id. exact (evstep_progress_trans _ _ _ _ R1 Run).
Qed.
(* THE TWO COLUMNS of the table of level m: the tail K takes a row of x - 2 blanks, and the price falls with x. *)
Definition prefixAt (m : nat) (K : list N) (t x : Z) : Prop := rowStands K (lp m) t x (t + readY m - x).
Section NextG.
Variables (m : nat) (K : list N) (t : Z).
Local Notation Q := (pk (S m)).
Local Notation p' := (lp m).
Local Notation KAg := (tokensA m K t).
Local Notation KBg := (tokensB m K t).
Hypothesis T6 : 6 <= t.
Hypothesis PA : prefixAt m K t t.
Hypothesis PB : prefixAt m K t (shifted m t).
Lemma runB_g (H : nat) r : Z.of_nat H = 6 * LN_ Q + 1200 * aL m + 678 ->
  Barr0 (retS KAg ([S0]^^H *> r)) -[tm]->+ freshReg p' (6 * LN_ p' - 1520 * aL m - 876) (pile KBg) r.
Proof.
  intro EH. destruct (PB H r) as (C & St & R1). rewrite <- Z_N_nat in R1. assert (E1 : Z.of_nat H = 6 * LN_ (S p') + 1200 * aL m + 678) by (rewrite (lp_pk m); lia).
  replace (t + readY m - shifted m t) with (- 80 * aL m - 50) in St by (unfold shifted, readY; lia).
  exact (progress_trans _ _ _ _ R1 (tailB_run (X := t) H E1 ltac:(lia) St _ _)).
Qed.
(* The register that reads the shorter row meets the marker at the odd price readY m and lands. It records the token shifted m t and starts
   fresh, whatever is behind the gap. *)
Lemma run_short (H : nat) X : let Y := 160 * aL m + 76 + 6 * LN_ Q - Z.of_nat H in (32 * Q + 30 <= H)%nat -> Y <= AP Q + 2 ->
  Barr0 (retS (Z.to_N (t - 2) :: K) ([S0]^^H *> X)) -[tm]->+ freshReg Q Y (pile KAg) X.
Proof.
  clear PB. intros Y HH Room.
  destruct (PA H X) as (C & St & R1). rewrite <- Z_N_nat in R1. pose proof (pk_ge (S m)) as HQ.
  assert (Od : Z.odd (40 * aL m + 13) = true) by (apply Z.odd_spec; exists (20 * aL m + 6); lia).
  pose proof (pow4_lin Q) as Pw.
  rewrite Z.add_simpl_l in St. unfold readY in St.
  pose proof (one_marker.one_marker (N.of_nat H) (M := p') (Y := 40 * aL m + 13) (X := t) (C := C)) as O.
  cbv zeta in O. rewrite Od, (lp_pk m), nat_N_Z in O.
  replace (4 * (40 * aL m + 13) + 24 + 6 * LN_ Q - Z.of_nat H) with Y in O by (unfold Y; lia).
  specialize (O ltac:(unfold fits, aL, pk in *; repeat split; lia) St Room (pile K) X).
  replace (Z.to_nat _) with (2 + N.to_nat (Z.to_N (shifted m t - 2)))%nat in O by (unfold shifted, readY, aL; lia).
  exact (progress_evstep_trans _ _ _ _ R1 O).
Qed.
Lemma runA_g r : Barr0 (retS KBg r) -[tm]->+ freshReg Q (400 * aL m + 226) (pile KAg) (mk6 *> r).
Proof.
  destruct (widths m) as (_ & _ & U).
  destruct (tokB1_val m) as [ET G]. unfold tokB1Z in ET. fold (LN_ Q) in ET.
  replace (400 * aL m + 226) with (160 * aL m + 76 + 6 * LN_ Q - Z.of_nat (N.to_nat (tokB1 m))) in * by lia.
  apply (run_short (N.to_nat (tokB1 m)) (mk6 *> r)); [lia|exact U].
Qed.
(* The two columns are the pair of the next level: its counter starts at the price startY m, and its constant is landY m. *)
Theorem memo_nextG : lvSt m (tokensA m K t) (tokensB m K t).
Proof.
  unfold lvSt. assert (A0 : 0 <= aL m) by (unfold aL; lia).
  assert (E1 : price (startY m) (landY m) 1 = 400 * aL m + 226) by (cbn [price]; unfold startY, landY; lia).
  unfold Pair, firstRow. rewrite E1, (lp_pk m). intros n v. split.
  - intros B Hn Room. set (H := Z.to_nat (6 * LN_ Q + 1200 * aL m + 678)). assert (EH : Z.of_nat H = 6 * LN_ Q + 1200 * aL m + 678) by (unfold H, LN_; lia).
    pose proof (runB_g H ([S0]^^(n - H) *> v) EH) as R. rewrite <- register_jump.zeros_add in R. replace (H + (n - H))%nat with n in R by lia.
    rewrite fresh_zeros in R. 2: { destruct (widths m) as (_ & W & _). lia. }
    replace B with (6 * LN_ p' - 1520 * aL m - 876 - Z.of_nat (n - H)) by (unfold B, landY; lia).
    exact (progress_evstep _ _ _ R).
  - intros _. exact (progress_evstep _ _ _ (runA_g ([S0]^^n *> v))).
Qed.
End NextG.
End counter_table.
