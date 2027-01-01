(* One pass of the counter over the stack of an early level: a row of blanks goes in, the stack comes back with a free gap. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require register_late fall_free machine_rules one_marker register_climb register_jump register_round register_view size_costs size_level
 sweep_round sweep_tape tape_walk train_left walk_left_end register_marker_climb.
From L3 Require Import row_gaps row_visit visit_landing register_size.

Module counter_fall.
Local Open Scope N_scope.
Local Open Scope Z_scope.
(* A fresh register falls through a train as soon as its price is even and at least 8/15 of the train (fall_early_value.arrives). *)
Definition crosses (q M : nat) (Y : Z) : Prop := (7 <= q)%nat /\ (1 <= M <= q + 3)%nat /\ Y <= price_register.AP M + 2 /\
  Z.even Y = true /\ 8 * p4 q <= 15 * Y.
End counter_fall.

Module counter_word.
Import size_costs machine_rules sweep_tape sweep_round register_round register_climb train_left register_view walk_left_end fall_free.
Notation retS := register_view.returned.
(* A row of blanks at the left end returns through the stack K. *)
Lemma back K n X : sweep_round.CHr (pile K) [] (repeat Tp (S n)) X -[tm]->+ Barr0 (retS K ([S0]^^n *> X)).
Proof. rewrite row_visit.ready_zeros. apply leftend_ret_frame. Qed.
(* A walk that has written its token X returns the row behind it. *)
Lemma walk_back K (X a : N) k R : (2 <= X)%N -> N.to_nat a = S (S k) -> row_visit.walkS (pile K) [X] a R -[tm]->+ Barr0 (retS ((X - 2)%N :: K) ([S0]^^k *> R)).
Proof.
  intros X2 E. rewrite (row_visit.walkS_chr _ _ _ _ k E), row_visit.ready_zeros.
  change (row_gaps.btoks [X]) with [2; N.to_nat X]. replace (N.to_nat X) with (2 + N.to_nat (X - 2)) by lia. exact (leftend_ret_frame ((X - 2)%N :: K) _).
Qed.
(* A register whose price is far enough below zero falls to the left end. The rest of the price is the gap behind its train. *)
Lemma fall p K Y R : 1 <= p -> (Y + 2 * LN_ p + 4 <= 0)%Z ->
  freshReg p Y (pile K) R -[tm]->+ Barr0 (retS K (openTrain Long p (Z.to_nat (- (Y + 2 * LN_ p + 4))) R)).
Proof.
  intros Hp HD. pose proof (price_register.toll_nonneg p) as T. unfold price_register.tollL in T. unfold freshReg.
  eapply progress_trans; [refine (dies false t1 p (or_intror eq_refl) Hp _ _ (Z.to_nat (- (Y + 2 * LN_ p + 4))) R _); unfold price_register.tollL, LN_ in *; lia|].
  exact (walk_left_end.leftend_ret_frame K _).
Qed.
(* A fresh register leaves one pair of digits and is fresh again, one size smaller. The lost size raises its price. *)
Lemma drop_fresh q l Y r : let Y1 := (Y + 6 * LN_ q + 2)%Z in 1 <= q -> (Y1 <= AP q + 2)%Z ->
  freshReg (S q) Y l r -[tm]->* freshReg q Y1 (pushMark l (6 * register_jump.LpN (S q))) r.
Proof.
  intros Y1 Hq Room. pose proof (Lp_pos (S q)) as L.
  pose proof (size_costs.room_bounds (S q)) as B1. pose proof (size_costs.room_bounds q) as B0. pose proof (Lp_ge q) as G. unfold LN_ in *. rewrite word_block.LpN_S in B1. rewrite register_jump.LpN_eq in *.
  pose proof (stands_fresh Y1 Hq eq_refl Room (fresh_stands q Y ltac:(unfold Y1, LN_ in *; rewrite ?register_jump.LpN_eq in *; lia)) l r) as R.
  unfold pushMark. replace (2 + N.to_nat _) with (Z.to_nat (6 * Z.of_N (register_jump.LpN (S q)) + 2)) by (rewrite register_jump.LpN_eq; lia). exact R.
Qed.
End counter_word.

Module counter_cycle.
Import register_late one_marker size_level size_costs train_left register_view.
Local Open Scope Z_scope.
Export size_costs(LN_) price_register(AP).
(* THE COUNTER in front of the left end: a register of p + 1 letters and one of p letters hand a row of blanks to each other. The price of the first
   one is `price` at S i in round trip i, and the second one takes its marker at the price s + 6 LN_ p less four times that. *)
Section Seq.
Variables (p : nat) (w s : Z).
Local Notation A i := (price w s (S i)).
Definition tripB (i : nat) : Z := s + 6 * LN_ p - 4 * A i.
(* What round trip i needs: both prices are even and large enough, and every gap is wide enough. *)
Definition tripOK (i : nat) : Prop := (Z.even (A i) = true /\ 6 * Z.of_nat (S p) + 16 <= A i <= A (S i) /\ A (S i) <= AP (S p) + 2) /\
  (Z.even (tripB i) = true /\ 6 * Z.of_nat p + 16 <= tripB i <= AP p + 2).
Definition trips_ok (k : nat) := forall i, (i < k)%nat -> tripOK i.
End Seq.
Import register_view train_left.
(* THE TWO STACKS. Round trip i leaves one mark on each side. The price of the register that takes the marker fixes it. *)
Fixpoint stacked (f : nat -> N) (K : list N) (k : nat) : list N := match k with O => K | S k' => f k' :: stacked f K k' end.
Section Visits.
Variables (p : nat) (KAc KBc : list N) (w s : Z).
Definition visK : nat -> list N := stacked (fun i => mark (S p) (price w s (S i))) KAc.
Definition visB : nat -> list N := stacked (fun i => mark p (tripB p w s i)) KBc.
End Visits.
Local Open Scope nat_scope.
(* A VISIT stands in front of a whole train of one size less: a fresh register of price Y over the stack K. The start of a level is visit 0. *)
Definition Start (p : nat) (K : list N) (Y : Z) (Fb : N) (R : side) : Q * tape :=
  freshReg (S p) Y (pile K) (train Long p (N.to_nat Fb) R).
(* It may take any part of the blanks in front of it as its own; the others belong to the tape behind it. *)
Lemma Start_split p K Y f g R : Start p K Y (f + N.of_nat g) R = Start p K Y f ([S0]^^g *> R).
Proof. unfold Start. rewrite N2Nat.inj_add, Nat2N.id, train_zeros. reflexivity. Qed.
End counter_cycle.

Module counter_pass.
Import size_costs register_late one_marker machine_rules sweep_tape register_round register_jump tape_walk train_left register_view walk_left_end
 counter_word counter_cycle register_climb.
(* One pass of the counter over the stack K stops with the blocks Hs and a free gap f in front of X (StopAt).
   A row of h blanks that returns through K leads to the next stop (Turn). *)
Section Pass.
Variables (M : nat) (Hs : list nat) (K : list N) (Y : Z).
Definition StopAt (f : N) (X : side) : Q * tape := freshReg M Y (pile K) (trainR Hs (Dd *> [S0]^^(N.to_nat f) *> X)).
Definition Turn (h : nat) (f : N) : Prop := forall X, Barr0 (retS K ([S0]^^h *> X)) -[tm]->* StopAt f X.
(* Both table columns make the same two turns: between them the register of the stop overflows, leaves the tape W behind it and a row of h2 blanks.
   The row h that is read changes only the first turn. *)
Theorem memo_prefix h f1 f2 (gap h2 : nat) W X : Turn h f1 -> (forall X, StopAt f1 X -[tm]->+ Barr0 (retS K ([S0]^^h2 *> W *> X))) -> Turn h2 f2 -> Barr0 (retS K ([S0]^^h *> mk6 *> [S0]^^gap *> X)) -[tm]->* StopAt f2 (W *> mk6 *> [S0]^^gap *> X).
Proof.
  intros T1 O T2. exact (evstep_trans _ _ _ _ (T1 _) (evstep_trans _ _ _ _ (progress_evstep _ _ _ (O _)) (T2 _))).
Qed.
End Pass.
(* TWO REGISTERS in front of the left end, of M letters over the stack K1 and of q letters over K2. A row of n blanks in front of K2 turns to the first
   one at the price A, and the row stays behind a marker. A row in front of K1 turns to the second one, with n in its gap. The number s never changes:
   neither in a round trip nor when the sizes change. It is what the register of the stop leaves to its reader (turnsAt). *)
Definition PairAt (M q : nat) (K1 K2 : list N) (s A lo : Z) : Prop := forall (n : nat) v, (let B := (s + 6 * LN_ M + 6 * LN_ q - A - Z.of_nat n)%Z in (lo <= Z.of_nat n)%Z -> (B <= AP q + 2)%Z ->
     Barr0 (retS K1 ([S0]^^n *> v)) -[tm]->* freshReg q B (pile K2) v) /\
  (1 <= n -> Barr0 (retS K2 ([S0]^^n *> v)) -[tm]->* freshReg M A (pile K1) (mk6 *> [S0]^^n *> v)).
(* THE TURN. The second register falls, and the first one stands in front of the whole train. *)
Theorem pair_turn M q K1 K2 (s A lo : Z) h : 1 <= q -> PairAt M q K1 K2 s A lo -> (lo <= Z.of_nat h)%Z ->
  let f := (A + Z.of_nat h - s - 6 * LN_ M - 8 * LN_ q - 4)%Z in (0 <= f)%Z -> Turn M (dts (S q)) K1 A h (Z.to_N f).
Proof.
  intros Hq W H0 f Hd X. unfold StopAt. rewrite !Z_N_nat.
  assert (L0 : (Z.of_nat q < LN_ q)%Z) by (pose proof (Lp_ge q); unfold LN_; rewrite register_jump.LpN_eq; lia). set (B := (s + 6 * LN_ M + 6 * LN_ q - A - Z.of_nat h)%Z). assert (EB : f = (- (B + 2 * LN_ q + 4))%Z) by (unfold B, f; lia).
  pose proof (size_costs.room_bounds q) as Q.
  eapply evstep_trans; [exact (proj1 (W h X) H0 ltac:(fold B; lia))|].
  eapply evstep_trans; [apply progress_evstep, (fall q K2 B X Hq); lia|]. rewrite <- EB.
  exact (proj2 (W (6 * Lp q) _) ltac:(pose proof (Lp_pos q); lia)).
Qed.
(* ONE STEP of a pair, whatever the registers do. The first register takes the markers h, Hs that the second one left, and leaves the mark t. The second one takes
   the marker in front of this mark. The sizes may change, the number s does not. *)
Theorem pair_step M q M' q' K1 K2 (s A A' lo : Z) (t h : N) Hs : let B := (s + 6 * LN_ M + 6 * LN_ q - A - Z.of_N t)%Z in
  PairAt M q K1 K2 s A lo -> (lo <= Z.of_N t)%Z -> (B <= AP q + 2)%Z -> (1 <= h)%N ->
  (forall r, freshReg M A (pile K1) (trainR (map N.to_nat (h :: Hs)) r) -[tm]->* freshReg M' A' (pile (t :: K1)) r) ->
  (forall (n : nat) r, let B' := (s + 6 * LN_ M' + 6 * LN_ q' - A' - Z.of_nat n)%Z in (B' <= AP q' + 2)%Z ->
    freshReg q B (pile K2) (trainR [n] r) -[tm]->* freshReg q' B' (pile (rev_append (h :: Hs) K2)) r) ->
  PairAt M' q' (t :: K1) (rev_append (h :: Hs) K2) s A' 0.
Proof.
  intros B W Lo B9 H1 TA TB n v. split.
  - intros B' _ U. pose proof (proj1 (W (N.to_nat t) (trainR [n] v))) as R. cbv zeta in R. rewrite N_nat_Z in R. exact (evstep_trans _ _ _ _ (R Lo B9) (TB n v U)).
  - intros _. rewrite train_left.returned_train. eapply evstep_trans; [exact (proj2 (W (N.to_nat h) _) ltac:(lia))|].
    change (mk6 *> [S0]^^(N.to_nat h) *> ?r) with (trainR [N.to_nat h] r). rewrite trainR_app. exact (TA (trainR [n] v)).
Qed.
(* THE ROUND TRIP, for any two sizes. Each register takes one marker, the one in front of the mark that the other register left. *)
Theorem round_trip M q K1 K2 (s A lo : Z) : let B := (s + 6 * LN_ q - 4 * A)%Z in let A1 := (16 * A + 6 * LN_ M - 24 * LN_ q - 3 * s)%Z in
  1 <= M -> 1 <= q -> Z.even A = true -> Z.even B = true -> (6 * Z.of_nat M + 16 <= A <= AP M + 2)%Z -> (6 * Z.of_nat q + 16 <= B <= AP q + 2)%Z ->
  (A1 <= AP M + 2)%Z -> (lo <= 6 * LN_ M + 3 * A)%Z -> PairAt M q K1 K2 s A lo ->
  PairAt M q (mark M A :: K1) (mark q B :: K2) s A1 0.
Proof.
  intros B A1 HM Hq EA EB [A0 A9] [B0 B9] R1 Lo W. assert (L0 : (0 <= LN_ q /\ 0 <= LN_ M)%Z) by (unfold LN_; lia).
  assert (MA : Z.of_N (mark M A) = (6 * LN_ M + 3 * A)%Z) by (unfold mark; lia). assert (MB : Z.of_N (mark q B) = (6 * LN_ q + 3 * B)%Z) by (unfold mark; lia).
  assert (E : (s + 6 * LN_ M + 6 * LN_ q - A - Z.of_N (mark M A) = B)%Z) by (unfold B; lia).
  pose proof (pair_step M q M q K1 K2 s A A1 lo (mark M A) (mark q B) [] W ltac:(lia)) as T. cbv zeta in T. rewrite E in T.
  apply (T B9 ltac:(lia)).
  - intro r. replace A1 with (4 * A + 6 * LN_ M - Z.of_nat (N.to_nat (mark q B)))%Z in * by (unfold A1, B in *; lia). exact (one_marker.comp1 M A _ _ _ HM A0 EA A9 R1).
  - intros n r U. replace (s + 6 * LN_ M + 6 * LN_ q - A1 - Z.of_nat n)%Z with (4 * B + 6 * LN_ q - Z.of_nat n)%Z in * by (unfold B, A1; lia).
    exact (one_marker.comp1 q B _ n r Hq B0 EB B9 U).
Qed.
Section BodyF.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables (KAc KBc : list N) (w s : Z).
Local Notation A i := (price w s (S i)).
Local Notation visK := (visK p KAc w s).
Local Notation visB := (visB p KBc w s).
Local Notation trips_ok := (trips_ok p w s).
(* The first row of a level has to hold the mark that the round trip before it left. Later rows find that mark on the stack. *)
Definition firstRow (k : nat) : Z := match k with O => 6 * LN_ (S p) + 3 * A 0 | _ => 0 end.
Definition Pair (k : nat) : Prop := PairAt (S p) p (visK k) (visB k) s (A k) (firstRow k).
Theorem trips k : Pair 0 -> trips_ok k -> Pair k.
Proof using Hp.
  intro P0. induction k as [|k IH]; intro Ok; [exact P0|]. specialize (IH (fun i Hi => Ok i (Nat.lt_lt_succ_r _ _ Hi))).
  destruct (Ok k (le_n _)) as ((EA & [A0 A9] & R1) & EB & B0). assert (L1 : LN_ (S p) = (4 * LN_ p + 1)%Z) by (unfold LN_; rewrite word_block.LpN_S; lia).
  unfold Pair. replace (A (S k)) with (16 * A k + 6 * LN_ (S p) - 24 * LN_ p - 3 * s)%Z in * by (cbn [price]; lia).
  apply (round_trip (S p) p _ _ s (A k) (firstRow k)); [lia|exact Hp|exact EA|exact EB|lia|exact B0|exact R1| |exact IH].
  destruct k; cbn [firstRow]; unfold LN_ in *; lia.
Qed.
(* The register of round trip k in front of its whole train takes the first marker, which leaves a mark on the stack. This is visit k + 1. *)
Theorem visit_takes k Fb R : let V := (4 * A k + 18 * LN_ p + 6)%Z in trips_ok (S k) -> (V <= AP (S p) + 2)%Z ->
  freshReg (S p) (A k) (pile (visK k)) (train Long (S p) Fb R) -[tm]->* freshReg (S p) V (pile (visK (S k))) (train Long p Fb R).
Proof using Hp.
  intros V Ok R2. destruct (Ok k (le_n _)) as ((EA & [A0 A9] & R1) & EB & B0 & B9).
  assert (L1 : LN_ (S p) = (4 * LN_ p + 1)%Z) by (unfold LN_; rewrite word_block.LpN_S; lia).
  assert (E : (4 * A k + 6 * LN_ (S p) - Z.of_nat (6 * Lp p) = V)%Z) by (unfold V; rewrite L1; unfold LN_; rewrite LpN_eq; lia).
  pose proof (one_marker.comp1 (S p) (A k) (pile (visK k)) (6 * Lp p) (train Long p Fb R) ltac:(lia) A0 EA ltac:(lia) ltac:(rewrite E; exact R2)) as Run.
  rewrite E in Run. exact Run.
Qed.
End BodyF.
(* A fresh register of price A takes a marker with H0 blanks, keeps the new letter, and takes a marker with H1 blanks. *)
Definition takesTwo (P : nat) (A : Z) (H0 H1 : nat) : Prop := let Y1 := (4 * A - 2 - Z.of_nat H0)%Z in
  Z.even A = true /\ (0 < A <= AP P + 2)%Z /\ 8 * P + 21 <= H0 /\ (6 * Z.of_nat (S P) + 16 <= Y1)%Z /\ Z.even Y1 = true /\
  (4 * Y1 + 6 * LN_ (S P) - Z.of_nat H1 <= AP (S P) + 2)%Z.
Theorem reent_run P A H0 H1 l r : let Y1 := (4 * A - 2 - Z.of_nat H0)%Z in 1 <= P -> takesTwo P A H0 H1 ->
  freshReg P A l (trainR [H0; H1] r) -[tm]->* freshReg (S P) (4 * Y1 + 6 * LN_ (S P) - Z.of_nat H1) (pushMark l (mark P (A + Y1))) r.
Proof.
  intros Y1 HP (Ev & (A0 & A9) & HH & Hc1 & Ev1 & Hh1). fold Y1 in Hc1, Ev1, Hh1. destruct P as [|M]; [lia|].
  assert (Od : Z.odd A = false) by (rewrite <- Z.negb_even, Ev; reflexivity).
  destruct (contact (N.of_nat H0) (M := M) (Y := A) ltac:(split; [lia|split; [lia|rewrite Od; discriminate]]) (fresh_stands M A A9)) as (C & W & Run).
  rewrite Od, !Z.add_0_r, nat_N_Z in W. fold Y1 in W.
  pose proof (evstep_trans _ _ _ _ (Run l (row_gaps.trailR [N.of_nat H1] r)) (even_marker H1 Hc1 Ev1 Hh1 W l r)) as O.
  cbn [row_gaps.trailR] in O. rewrite !Nat2N.id in O.
  match type of O with context [ls l [2; ?t]%nat] => replace t with (2 + N.to_nat (mark (S M) (A + Y1)))%nat in O end; [exact O|].
  unfold mark, LN_. lia.
Qed.
End counter_pass.

Module counter_pass_even.
Import one_marker size_costs register_round register_climb register_view counter_word counter_cycle counter_pass register_jump.
Local Open Scope Z_scope.
(* THE ROUND THAT CHANGES THE SIZES. The second register uses up its size and takes the marker with one letter less. The first one takes
   that marker and the block behind it, and keeps a letter. So M + 1 and q - 1 letters make the next round trips, with the same s. *)
Section Shift.
Variables (M q : nat) (s A : Z).
Definition shiftY : Z := 4 * A - 2 - 6 * LN_ q.
Definition shiftB : Z := s + 24 * LN_ q - 16 * A + 6 * LN_ (q - 1) + 8.
Definition shiftA : Z := 4 * shiftY + 6 * LN_ (S M) - 6 * LN_ (q - 1) - 3 * shiftB.
Definition shiftOK : Prop := takesTwo M A (6 * Lp q) (N.to_nat (mark (q - 1) shiftB)) /\ Z.even shiftB = true /\ 6 * Z.of_nat (q - 1) + 16 <= shiftB <= AP (q - 1) + 2 /\
  shiftB - 6 * LN_ (q - 1) - 2 <= AP q + 2.
End Shift.
Theorem pair_shift M q K1 K2 (s A lo : Z) : (1 <= M)%nat -> (2 <= q)%nat -> let t := mark M (A + shiftY q A) in let B := shiftB q s A in
  lo <= Z.of_N t -> shiftOK M q s A -> PairAt M q K1 K2 s A lo ->
  PairAt (S M) (q - 1) (t :: K1) (mark (q - 1) B :: 6 * register_jump.LpN q :: K2)%N s (shiftA M q s A) 0.
Proof.
  intros HM Hq' t B HL (Two & EB & [B0 B9] & U0) W. fold B in Two, EB, B0, B9, U0.
  destruct q as [|q]; [lia|]. replace (S q - 1)%nat with q in * by lia. assert (Hq : (1 <= q)%nat) by lia. pose proof (Lp_pos (S q)) as LP.
  assert (L0 : 0 <= LN_ q /\ 0 <= LN_ M) by (unfold LN_; lia). assert (Lq : 6 * LN_ (S q) = Z.of_nat (6 * Lp (S q))) by (unfold LN_; rewrite LpN_eq; lia).
  assert (Et : Z.of_N t = 6 * LN_ M + 3 * (A + shiftY (S q) A)).
  { destruct Two as (_ & A0 & _ & Y0 & _). rewrite <- Lq in Y0. unfold t, mark, shiftY. lia. }
  assert (Em : Z.of_nat (N.to_nat (mark q B)) = 6 * LN_ q + 3 * B) by (unfold mark; lia).
  assert (E : s + 6 * LN_ M + 6 * LN_ (S q) - A - Z.of_N t = B - 6 * LN_ q - 2) by (unfold B, shiftB, shiftY in *; replace (S q - 1)%nat with q in * by lia; lia).
  assert (E6 : N.to_nat (6 * LpN (S q)) = (6 * Lp (S q))%nat) by (rewrite LpN_eq; lia).
  pose proof (pair_step M (S q) (S M) q K1 K2 s A (shiftA M (S q) s A) lo t (6 * LpN (S q)) [mark q B] W HL) as T. cbv zeta in T. rewrite E in T. apply (T U0 ltac:(lia)); clear T W.
  - intro r. cbn [map]. rewrite E6.
    pose proof (reent_run M A _ _ (pile K1) r HM Two) as O. rewrite <- Lq, Em in O.
    replace (4 * (4 * A - 2 - 6 * LN_ (S q)) + 6 * LN_ (S M) - (6 * LN_ q + 3 * B)) with (shiftA M (S q) s A) in O
      by (unfold shiftA, shiftY, B; replace (S q - 1)%nat with q by lia; lia).
    exact O.
  - intros n r U. eapply evstep_trans; [apply (drop_fresh q); [exact Hq|lia]|]. replace (B - 6 * LN_ q - 2 + 6 * LN_ q + 2) with B by lia.
    replace (_ - Z.of_nat n) with (4 * B + 6 * LN_ q - Z.of_nat n) in * by (unfold shiftA, shiftB, shiftY, B in *; replace (S q - 1)%nat with q in * by lia; lia).
    exact (one_marker.comp1 q B (pushMark (pile K2) (6 * LpN (S q))) n r Hq B0 EB B9 U).
Qed.
End counter_pass_even.
