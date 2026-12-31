(* ONE FALL. A register runs through a train of markers. This file has the one rule for one marker (step). It holds for both tails that a register can have behind
   its last digit: t1 for a register that comes from the left, tE for the child of an overflowed parent.
   The price Y of a register in front of a gap G is its value less G - 2. A register whose head digit is 0 stands one bank above the one with digit 1, and `bank` adds this to the value.
   At a marker in front of the gap H the price goes on by Y -> 4 Y - H - 2, whatever the register was. A wide gap H settles its word (settle, step). A narrow one
   does not, but a price above the bank keeps the head digit, and then only length, value and gap of the word count (At, low_step).
   The whole fall (fall) is one theorem for both tails and every word: down to the last k markers by wide steps, there at most one turn of the bank, then low steps.
   What stands behind the train is read once for each tail (fall_long, fall_short). The word settles there in the first c blanks: its value and the gap both fall
   by c, so nobody needs its letters. A merge, a fresh register and both children end so. *)
From L3 Require Import b2_to_s3_walk d18_to_d26_hand d25_to_s5_absorb e15_to_e17_bval e17_to_e54_endl e22_aend_to_aend e54_to_e90_res e9_to_e16_pi
 r2_to_r6_sym r_to_t_count lin3e17_word lin3c1_entry lin3zh_cross c1_to_s8_bor e93_to_e191_boundary.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e19_can lin3e82_word lin3e16_child.
From Coq Require Import Bool Arith List NArith ZArith Lia.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3s7_blk lin3e15_psi lin3e17_word lin3zh_cross lin3e17_val
 lin3e17_law lin3d28_dd lin3e107_cfold lin3e9_unit lin3e17_any lin3e82_word lin3e93_hd0 lin3e22_climb lin3e22_aend lin3r20_jumpc lin3r20_round.
Local Open Scope Z_scope.
Local Notation q4 n := (4 ^ Z.of_nat n).

(* The price of a register counts its head digit: the digit 0 stands one full bank above the digit 1. *)
Definition bank (hb : bool) (M : nat) : Z := if hb then q4 (S M) else 0.
Lemma q4S n : q4 (S n) = 4 * q4 n.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma q4_pos n : 0 < q4 n.
Proof. apply Z.pow_pos_nonneg; lia. Qed.
Lemma q4_add a b : q4 (a + b) = q4 a * q4 b.
Proof. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.
Lemma regP_cells Hd w : hok Hd = true -> rl (regP Hd w) = (N.to_nat (cellsW w) + 6 * length w + Z.to_nat (hv Hd) + 3 * length Hd + 8)%nat.
Proof.
  intro H. unfold regP. rewrite lin3s7_cells.rl_enc_cellsD. cbn [app]. cbn [lin3s5_child.cellsD]. rewrite !lin3s7_cells.cellsD_app.
  pose proof (lin3s7_cells.cellsD_dg w). destruct Hd as [|h [|]]; try discriminate; cbn [lin3s5_child.cellsD hv length]; lia.
Qed.
(* a register of M letters in front of a gap, with its price *)
Definition Reg (M : nat) (hb : bool) (w : list ps) (G : N) (Y : Z) : Prop :=
  okG w /\ length w = M /\ (6 <= G)%N /\ Ew w + bank hb M - Z.of_N (G - 2) = Y.
(* A register that has g blanks left in front of a marker takes one digit more. The digit is C or Dp for g = 0, 2. Only the tail t1 with g = 2 uses four blanks from behind the marker and carries. *)
Lemma touch T g M X h : tail T -> (g = 0 \/ g = 2)%nat -> (1 <= M)%nat -> length X = M -> ~ In pBp X -> 0 <= Ew X + bank h M ->
  exists Y h2 (a e : nat), length Y = S M /\ (a <= 4)%nat /\ Ew Y + bank h2 (S M) + Z.of_nat a = 4 * (Ew X + bank h M) + 4 * (1 - Z.of_nat g) /\ (0 <= Ew X -> h2 = h) /\
    forall l n r, cfgR l n (reg h X) (tc T *> [S0]^^g *> mk6 *> [S0]^^a *> r) -[tm]->* cfgR l (e + n) (reg h2 Y) (tc T *> r).
Proof.
  intros HT G M1 LX NoB V0.
  assert (P : T = t1 /\ g = 2%nat \/ exists x, lin3e88_pure.pureC false T g = Some x /\ edg x = 1 - Z.of_nat g).
  { destruct HT as [-> | ->]; [right|]; destruct G as [-> | ->]; [exists pC|exists pDp|right; exists pC|left]; split; reflexivity. }
  destruct P as [[-> ->] | (x & Px & Dx)]; [clear HT G|].
  2: {
    destruct (lin3e88_pure.idw_pure false T [hdd h] X g x Px HT) as (z & Ez & Hz). cbn [tin rin] in Ez, Hz.
    exists (X ++ [x]), h, 0%nat, 0%nat. split; [rewrite length_app, LX; cbn [length]; lia|]. split; [lia|]. split.
    + rewrite Ew_app. cbn [Ew length]. rewrite Dx. change (q4 1) with 4. assert (B : bank h (S M) = 4 * bank h M) by (destruct h; [exact (q4S (S M))|reflexivity]). rewrite B. lia.
    + split; [reflexivity|]. intros l n r. change (reg h X) with (regP [hdd h] X). rewrite (mark_ident _ _ _ _ _ l _ _ Ez), Hz. apply evstep_refl. }
  - destruct (rnd (X ++ [pDp])) as [[Y c2] e] eqn:E2.
    assert (C2 : c2 = true -> Ew X < 0).
    { intros ->. destruct (carry_top _ _ _ E2) as [E0|[v E0]].
      - destruct X; discriminate.
      - destruct X as [|x X']; [cbn [length] in LX; lia|]. cbn [app] in E0. injection E0 as -> _. exact (Ew_Dp X'). }
    assert (C3 : c2 = true -> h = true) by (intros E; specialize (C2 E); destruct h; [reflexivity|cbn [bank] in V0; lia]).
    destruct (rnd_law _ _ _ _ E2) as (LY & EY & [(-> & _ & _) | (-> & _ & _)]).
    2: { exfalso. pose proof (rndc_law _ true Y c2 false (noBp_snoc X NoB) E2) as (_ & Hf & _). discriminate. }
    rewrite length_app, LX in LY, EY. cbn [length] in LY, EY. replace (M + 1)%nat with (S M) in LY, EY by lia.
    rewrite Ew_app in EY. cbn [Ew edg length b2z] in EY. change (q4 1) with 4 in EY.
    exists Y, (if c2 then false else h), 4%nat, 3%nat. split; [exact LY|]. split; [lia|]. split.
    + rewrite EY. pose proof (q4S (S M)) as Q. destruct c2; [rewrite (C3 eq_refl)|destruct h]; cbn [b2z bank]; lia.
    + split; [destruct c2; [specialize (C2 eq_refl); lia|reflexivity]|]. intros l n r. pose proof (wcontact [hdd h] X l n r (lin3e17_word.hdd_le h) NoB _ _ _ E2) as R.
      assert (AL : (addLast c2 (2 :: [hdd h]) = 2 :: [hdd (if c2 then false else h)])%nat) by (destruct c2; [rewrite (C3 eq_refl)|]; reflexivity).
      rewrite AL in R. exact (progress_evstep _ _ _ R).
Qed.
(* A wide gap picks a word without the mark B' for the register, before it meets the marker. *)
Lemma unmark T M hb w (m : nat) : tail T -> (1 <= M)%nat -> length w = M -> let V := Ew w + bank hb M - 4 * Z.of_nat m in 0 <= V ->
  exists X h k, length X = M /\ ~ In pBp X /\ Ew X + bank h M = V /\ (0 <= Ew w - 4 * Z.of_nat m -> h = hb) /\
    forall l n r, cfgR l n (reg hb w) (tc T *> [S0]^^(4 * m) *> r) -[tm]->* cfgR l (3 * k + n) (reg h X) (tc T *> r).
Proof.
  intros HT M1 L V T0. assert (NE : w <> []) by (intros ->; cbn [length] in L; lia).
  destruct (seek_reads _ m w (Nat.lt_succ_diag_r _)) as (Hk & NoB). set (k := seek _ m w) in *.
  destruct (lin3e88_law.runs_word k w hb NE) as (c & _ & HC & EX & R1).
  { apply lin3c1_entry.carries. rewrite Hk, L. unfold V, bank in T0. destruct hb; cbn [b2z]; lia. }
  rewrite Hk in EX, R1. exists (itw k w), (if c then false else hb), k. split; [rewrite itw_length; exact L|]. split; [exact NoB|]. split.
  - unfold V. rewrite EX, L. destruct c; [rewrite (HC eq_refl)|]; cbn [b2z bank]; lia.
  - split; [pose proof (Ew_ub (itw k w)) as U; rewrite EX, itw_length in U; destruct c; [cbn [b2z] in U; lia|reflexivity]|]. specialize (R1 false T [hdd hb] (lin3e17_word.hdd_le hb) HT ltac:(intro E; rewrite (HC E); reflexivity)).
    replace (lin3e88_law.hdc c [hdd hb]) with [hdd (if c then false else hb)] in R1 by (destruct c; reflexivity). exact R1.
Qed.
Lemma bank_4 M h : q4 (S M) * (1 - Z.of_nat (hdd h)) = bank h M.
Proof. destruct h; cbn [hdd bank]; lia. Qed.
Lemma digit_hdd h : (h <= 1)%nat -> exists b, h = hdd b.
Proof. destruct h as [|[|h]]; [exists true|exists false|lia]; reflexivity. Qed.
(* A register meets a marker in front of a wide gap: the gap settles its word. The price goes on as if the word had fitted. *)
Lemma settle T g M hb w (m : nat) (H : N) : tail T -> (g = 0 \/ g = 2)%nat -> (1 <= M)%nat -> length w = M ->
  let V := Ew w + bank hb M - 4 * Z.of_nat m in
  Z.of_nat g <= V -> 4 * Z.of_nat M + 18 <= Z.of_N H ->
  exists hb' w' (G' : N) d, Reg (S M) hb' w' G' (4 * V + 4 * (1 - Z.of_nat g) + 2 - Z.of_N H) /\
    forall c l r, cfgR l c (reg hb w) (tc T *> [S0]^^(4 * m + g) *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->*
      cfgR l (d + c) (reg hb' w') (tc T *> [S0]^^(N.to_nat G') *> r).
Proof.
  intros HT G M1 L V T0 HH.
  destruct (unmark T M hb w m HT M1 L ltac:(cbv zeta; lia)) as (X & h1 & k & LX & NoB & V1 & _ & R1). fold V in V1.
  destruct (touch T g M X h1 HT G M1 LX NoB ltac:(lia)) as (Y & h2 & a & e & LY & A4 & V2 & _ & R2). rewrite V1 in V2.
  destruct (tailnorm false T (hdd h2) Y (Forall_inv (lin3e17_word.hdd_le h2)) HT ltac:(intros E; rewrite E in LY; discriminate)) as (h & W & k3 & cc & Hh & KW & LW & VW & CW & R3).
  { destruct h2; cbn [hdd bank] in *; [discriminate|]. intros _. destruct G as [-> | ->]; lia. }
  rewrite LY, bank_4 in *. destruct (digit_hdd h Hh) as (h3 & ->).
  rewrite bank_4 in VW. exists h3, W, (H - N.of_nat a - N.of_nat cc)%N, (3 * k3 + e + 3 * k)%nat.
  split; [split; [exact KW|]; split; [exact LW|]; split; [lia|lia]|].
  intros n l r. rewrite zeros_add. eapply evstep_trans; [exact (R1 l n _)|].
  replace (N.to_nat H) with (a + (cc + N.to_nat (H - N.of_nat a - N.of_nat cc)))%nat by lia. rewrite (zeros_add a), (zeros_add cc).
  eapply evstep_trans; [exact (R2 l _ _)|].
  replace (3 * k3 + e + 3 * k + n)%nat with (3 * k3 + (e + (3 * k + n)))%nat by lia. exact (R3 l _ _).
Qed.
(* one marker in front of the gap H *)
Definition Cross T (H : N) hb w (G : N) hb' w' (G' : N) : Prop := exists e, forall c l rr,
  cfgR l c (reg hb w) (tc T *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->*
  cfgR l (e + c) (reg hb' w') (tc T *> [S0]^^(N.to_nat G') *> rr).
(* THE STEP. An even price of at least 2 goes on by one rule at every wide gap, whatever the word: the gap settles it. *)
Theorem step T M n hb w G Y : tail T -> (1 <= M)%nat -> (2 | Y) -> 2 <= Y -> 2 * Z.of_nat M + 10 <= q4 (S n) -> Reg M hb w G Y ->
  exists hb' w' G', Reg (S M) hb' w' G' (4 * Y - 2 * q4 (S n)) /\ Cross T (6 * LpN n) hb w G hb' w' G'.
Proof.
  intros HT M1 [v V2] Y0 W (_ & Lw & HG & EV).
  pose proof (six_LpN n) as SL. pose proof (lin3e19_can.p4_NZ (S n)) as PZ. destruct (lin3c1_entry.Ew_mod4 w) as [e Ee].
  assert (exists y, bank hb M = 4 * y) as [y By] by (destruct hb; [exists (q4 M); apply q4S|exists 0; reflexivity]).
  assert (exists m g, N.to_nat G = 4 * m + g /\ (g = 0 \/ g = 2))%nat as (m & g & Em & Hg) by (exists (N.to_nat (G / 4)), (N.to_nat (G mod 4)); clear - EV Ee By V2 HG; lia).
  assert (EV' : Ew w + bank hb M - 4 * Z.of_nat m = Y + Z.of_nat g - 2) by (clear - EV Em HG; lia).
  destruct (settle T g M hb w m (6 * LpN n)%N HT Hg M1 Lw) as (h & w' & G' & d & A2 & Run); [rewrite EV'; clear - Y0; lia|clear - SL PZ W; lia|].
  rewrite EV' in A2. replace (4 * (Y + Z.of_nat g - 2) + 4 * (1 - Z.of_nat g) + 2 - Z.of_N (6 * LpN n)) with (4 * Y - 2 * q4 (S n)) in A2 by (clear - SL PZ; lia).
  exists h, w', G'. split; [exact A2|]. exists d. intros c l rr. rewrite Em. exact (Run c l rr).
Qed.
Lemma tally T H hb w (G : N) hb' w' (G' : N) c d : length w' = S (length w) ->
  (forall l rr, cfgR l c (reg hb w) (tc T *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->*
     cfgR l d (reg hb' w') (tc T *> [S0]^^(N.to_nat G') *> rr)) ->
  (N.of_nat d + cellsW w' + N.of_nat (hdd hb') + G' = N.of_nat c + cellsW w + N.of_nat (hdd hb) + G + H)%N.
Proof.
  intros L Go.
  pose proof (lin3b1_jump.conserve_R c (reg hb w) (tc T ++ [S0]^^(N.to_nat G) ++ mk6 ++ [S0]^^(N.to_nat H)) d (reg hb' w') (tc T ++ [S0]^^(N.to_nat G'))
    ltac:(intros l rr; rewrite !Str_app_assoc; exact (Go l rr))) as Q.
  rewrite !length_app, !lpow_length, !reg_cells, L in Q. cbn [length mk6] in Q. clear - Q. lia.
Qed.
(* Below its bank the register turns to the next bank, before it meets a marker. *)
Lemma turn T M w G Y : tail T -> (1 <= M)%nat -> Reg M true w G Y -> Y - q4 (S M) <= - (5 * Z.of_nat M + 8) ->
  exists w' (G' : N) (e : nat), Reg M false w' G' Y /\ (N.of_nat e + cellsW w' + 1 + G' = cellsW w + G)%N /\
    forall l c rr, cfgR l c (reg true w) (tc T *> [S0]^^(N.to_nat G) *> rr) -[tm]->* cfgR l (e + c) (reg false w') (tc T *> [S0]^^(N.to_nat G') *> rr).
Proof.
  intros HT M1 (Kw & L & G6 & E) Far. pose proof (six_LpN M) as SL. pose proof (lin3e19_can.p4_NZ (S M)) as PZ.
  assert (B : (2 <= LpN M)%N) by (destruct M as [|m]; [lia|]; rewrite LpN_S; pose proof (LpN_pos m); lia).
  set (W := blkN M (LpN M - 1)). assert (K : okG W) by (apply blk_okG; lia). assert (LW : length W = M) by apply blkN_length.
  assert (I : idx W = (LpN M - 1)%N) by (apply idx_blkN; lia). pose proof (idx3 W (okG_fex _ K)) as J. pose proof (lin3s9_fresh.cellsW_le W) as C.
  rewrite LW, I in J. rewrite LW in C. cbn [bank] in E.
  destruct (jump_word T (Some true) (Some false) w W G (Z.to_N (Ew W - Y + 2)) HT ltac:(split; discriminate) Kw K ltac:(congruence)
    ltac:(rewrite L; cbn [headBank]; lia) (or_intror (conj eq_refl eq_refl))) as (d & Cd & Run). cbn [headCell] in Cd.
  exists W, (Z.to_N (Ew W - Y + 2)), d. split; [|split; [lia|exact (fun l c rr => Run l c rr)]].
  split; [exact K|]. split; [exact LW|]. split; [lia|cbn [bank]; lia].
Qed.
Lemma train_cells n : N.of_nat (tlenN (dtsN (S n))) = (6 * N.of_nat (S n) + 6 + qK n)%N.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite dtsN_S. cbn [tlenN qK]. rewrite Nat2N.inj_add, IH. lia. Qed.
(* A train of 11 markers is long enough: half of it gives the k of the fall. *)
Lemma half_long q : (11 <= q)%nat -> exists k, (2 <= k /\ 2 * k + 3 <= q <= 2 * k + 4)%nat /\ 10 * Z.of_nat q + 21 < q4 k.
Proof.
  intro Q. assert (B : forall m, 20 * Z.of_nat (m + 4) + 61 < q4 (m + 4)) by (induction m as [|m IH]; [reflexivity|]; cbn [Nat.add]; rewrite q4S; lia).
  exists (Nat.div2 (q - 3)). pose proof (Nat.div2_odd (q - 3)) as D. specialize (B (Nat.div2 (q - 3) - 4)%nat).
  destruct (Nat.odd (q - 3)); cbn [Nat.b2n] in D; replace (Nat.div2 (q - 3) - 4 + 4)%nat with (Nat.div2 (q - 3)) in B by lia; lia.
Qed.
(* The same for any word: only length, value and gap count. *)
Definition At (M : nat) hb (w : list ps) (G : N) (Y : Z) : Prop := length w = M /\ (2 <= G)%N /\ Ew w + bank hb M - Z.of_N (G - 2) = Y.
(* Before a marker or an end: the gap is read down to 0 or 2 blanks. A price that has not used up the bank keeps the head digit. *)
Lemma settled T M hb w G Y : tail T -> (1 <= M)%nat -> (2 | Y) -> bank hb M <= Y -> At M hb w G Y ->
  exists X d e, (d <= 1)%nat /\ length X = M /\ ~ In pBp X /\ 0 <= Ew X /\ Ew X + bank hb M = Y + 2 * Z.of_nat d - 2 /\
    forall l c r, cfgR l c (reg hb w) (tc T *> [S0]^^(N.to_nat G) *> r) -[tm]->* cfgR l (e + c) (reg hb X) (tc T *> [S0]^^(2 * d) *> r).
Proof.
  intros HT M1 [v V2] Y0 (Lw & HG & EV). destruct (lin3c1_entry.Ew_mod4 w) as [e Ee].
  assert (exists y, bank hb M = 4 * y) as [y By] by (destruct hb; [exists (q4 M); apply q4S|exists 0; reflexivity]).
  assert (exists m d, N.to_nat G = 4 * m + 2 * d /\ d <= 1)%nat as (m & d & Em & Hd) by (exists (N.to_nat (G / 4)), (N.to_nat (G mod 4 / 2)); clear - EV Ee By V2 HG; lia).
  assert (B : 0 <= bank hb M) by (destruct hb; cbn [bank]; [apply Z.lt_le_incl, q4_pos|lia]).
  assert (EV' : Ew w - 4 * Z.of_nat m = Y - bank hb M + 2 * Z.of_nat d - 2 /\ 0 <= Ew w - 4 * Z.of_nat m) by (clear - EV Ee Em HG By V2 Y0 Hd; lia).
  destruct EV' as (EV' & P). destruct (unmark T M hb w m HT M1 Lw ltac:(cbv zeta; lia)) as (X & h1 & k & LX & NoB & V1 & Eh & R1).
  rewrite (Eh P) in *. exists X, d, (3 * k)%nat. split; [exact Hd|]. split; [exact LX|]. split; [exact NoB|]. split; [lia|]. split; [lia|].
  intros l c r. rewrite Em, zeros_add. exact (R1 l c _).
Qed.
Lemma low_step T M H hb w G Y : tail T -> (1 <= M)%nat -> (6 <= H)%N -> (2 | Y) -> bank hb M <= Y -> At M hb w G Y ->
  exists w' G' e, At (S M) hb w' G' (4 * Y - Z.of_N H - 2) /\ forall l c r,
    cfgR l c (reg hb w) (tc T *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->* cfgR l (e + c) (reg hb w') (tc T *> [S0]^^(N.to_nat G') *> r).
Proof.
  intros HT M1 H6 Ev Y0 A.
  destruct (settled T M hb w G Y HT M1 Ev Y0 A) as (X & d & e & Hd & LX & NoB & P & V & R1).
  assert (B : 0 <= bank hb M) by (destruct hb; cbn [bank]; [apply Z.lt_le_incl, q4_pos|lia]).
  destruct (touch T (2 * d) M X hb HT ltac:(clear - Hd; lia) M1 LX NoB ltac:(lia)) as (Z & h2 & a & f & LZ & A4 & VZ & Eh & R2). rewrite (Eh P) in *.
  exists Z, (H - N.of_nat a)%N, (f + e)%nat. split; [split; [exact LZ|]; split; lia|].
  intros l c r. eapply evstep_trans; [exact (R1 l c _)|]. replace (N.to_nat H) with (a + N.to_nat (H - N.of_nat a))%nat by lia.
  rewrite zeros_add, <- Nat.add_assoc. exact (R2 l _ _).
Qed.
(* A price that is even and leaves 8/15 of the train above the bank leads through all of it with its head digit, whatever the word. *)
Lemma low_train T hb : tail T -> forall n M w G Y, (1 <= M)%nat -> (2 | Y) -> 8 * q4 n <= 15 * (Y - bank hb M) -> At M hb w G Y ->
  exists w' G' Y' e, At (n + M) hb w' G' Y' /\ (2 | Y') /\ 15 * Y' = 15 * (q4 n * Y) - 8 * (q4 n * q4 n) + 8 /\ bank hb (n + M) <= Y' /\
    forall l c r, cfgR l c (reg hb w) (tc T *> [S0]^^(N.to_nat G) *> trainR (dts n) r) -[tm]->* cfgR l (e + c) (reg hb w') (tc T *> [S0]^^(N.to_nat G') *> r).
Proof.
  intros HT. induction n as [|n IH]; intros M w G Y M1 Ev Low A.
  - exists w, G, Y, 0%nat. change (q4 0) with 1 in *. split; [exact A|]. split; [exact Ev|]. split; [ring|]. split; [cbn [Nat.add]; lia|]. intros. apply evstep_refl.
  - pose proof (q4_pos n) as Q. rewrite q4S in *. assert (B : bank hb (S M) = 4 * bank hb M) by (destruct hb; [exact (q4S (S M))|reflexivity]).
    pose proof (six_LpN n) as SL. pose proof (lin3e19_can.p4_NZ (S n)) as PZ. pose proof (LpN_pos n) as LP.
    destruct (low_step T M (6 * LpN n) hb w G Y HT M1 ltac:(lia) Ev ltac:(lia) A) as (w1 & G1 & e1 & A1 & R1).
    replace (4 * Y - Z.of_N (6 * LpN n) - 2) with (4 * Y - 2 * (4 * q4 n)) in A1 by (rewrite <- q4S; clear - SL PZ; lia).
    destruct (IH (S M) w1 G1 (4 * Y - 2 * (4 * q4 n)) ltac:(lia) ltac:(destruct Ev as [v ->]; exists (4 * v - 4 * q4 n); ring) ltac:(rewrite B; lia) A1) as (w2 & G2 & Y2 & e2 & A2 & Ev2 & V2 & P2 & R2).
    exists w2, G2, Y2, (e2 + e1)%nat. replace (S n + M)%nat with (n + S M)%nat by lia. split; [exact A2|]. split; [exact Ev2|]. split; [rewrite V2; ring|]. split; [exact P2|].
    intros l c r. rewrite trainR_S, <- Nat.add_assoc. exact (evstep_trans _ _ _ _ (R1 l c _) (R2 l _ r)).
Qed.
(* A number on the grid of q is 0 or at least q away from it. *)
Lemma grid q D : 0 < q -> q * D = 0 \/ q <= q * D \/ q * D <= - q.
Proof. intro Q. destruct (Z.lt_trichotomy D 0) as [H|[->|H]]; [right; right; nia|left; ring|right; left; nia]. Qed.
Section Fall.
Variables (T : tailT) (k p r : nat) (K : Z).
Hypotheses (HT : tail T) (KP : (2 * k + 3 <= p)%nat) (RP : (1 <= r <= p + 3)%nat) (Size : 10 * Z.of_nat p + 21 < q4 k) (K0 : 0 <= K).
Lemma bank_add h i : bank h (r + i) = q4 i * bank h r.
Proof. destruct h; cbn [bank]; [rewrite <- q4_add; f_equal; lia|ring]. Qed.
(* Down to the last k markers the gaps are wide: the step goes on, and the price is not compared with the bank. *)
Lemma wide_train i : forall t hb w G Y, (t + (i + k) = p)%nat -> (2 | Y) -> 15 * Y = 8 * q4 (i + k) + q4 t * K -> Reg (r + t) hb w G Y ->
  exists h w' G' Y' e, Reg (r + (t + i)) h w' G' Y' /\ (2 | Y') /\ 15 * Y' = 8 * q4 k + q4 (t + i) * K /\
    forall l c rr, cfgR l c (reg hb w) (tc T *> [S0]^^(N.to_nat G) *> trainR (dts (i + k)) rr) -[tm]->*
      cfgR l (e + c) (reg h w') (tc T *> [S0]^^(N.to_nat G') *> trainR (dts k) rr).
Proof.
  induction i as [|i IH]; intros t hb w G Y Sum Ev A R.
  - exists hb, w, G, Y, 0%nat. rewrite Nat.add_0_r in *. split; [exact R|]. split; [exact Ev|]. split; [exact A|]. intros. apply evstep_refl.
  - cbn [Nat.add] in *. pose proof (q4_pos i) as Qi. pose proof (q4_pos k) as Qk. pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ (q4_pos t)) K0) as N0.
    pose proof (Z.mul_le_mono_nonneg_r 1 (q4 i) (q4 k) ltac:(lia) ltac:(lia)) as Q.
    destruct (step T (r + t) (i + k) hb w G Y HT ltac:(lia) Ev ltac:(rewrite q4S, q4_add in A; lia) ltac:(rewrite q4S, q4_add; lia) R) as (h1 & w1 & G1 & R1 & (e1 & Go)).
    replace (S (r + t)) with (r + S t)%nat in R1 by lia.
    destruct (IH (S t) h1 w1 G1 (4 * Y - 2 * q4 (S (i + k))) ltac:(lia) ltac:(destruct Ev as [v ->]; exists (4 * v - q4 (S (i + k))); ring) ltac:(rewrite !q4S in *; lia) R1)
      as (h & w' & G' & Y' & e & R' & Ev' & V & Run).
    exists h, w', G', Y', (e + e1)%nat. replace (t + S i)%nat with (S t + i)%nat by lia. split; [exact R'|]. split; [exact Ev'|]. split; [exact V|].
    intros l c rr. rewrite trainR_S, <- Nat.add_assoc. exact (evstep_trans _ _ _ _ (Go c l _) (Run l _ rr)).
Qed.
(* THE FALL. The register stands in front of the last n of p markers, and its price is K / 15 on the grid 4^(p-n) above the 8/15 of the train.
   In front of the last k markers this grid is wide, so the price is either above the bank or far below it, and then the register turns.
   Behind the train the grid 4^p / 15 keeps the value away from both ends of its range, so that any end can be read there. *)
Theorem fall n t hb w G Y : (t + n = p)%nat -> (k <= n)%nat -> (2 | Y) -> 15 * Y = 8 * q4 n + q4 t * K -> Reg (r + t) hb w G Y ->
  exists h X d e, let L := (r + p)%nat in (d <= 1)%nat /\ length X = L /\ ~ In pBp X /\
    15 * (Ew X + bank h L) = q4 p * K + 30 * Z.of_nat d - 22 /\ q4 p <= 15 * Ew X + 22 /\ q4 p <= 15 * (q4 (S L) - Ew X) + 8 /\
    forall l c rr, cfgR l c (reg hb w) (tc T *> [S0]^^(N.to_nat G) *> trainR (dts n) rr) -[tm]->* cfgR l (e + c) (reg h X) (tc T *> [S0]^^(2 * d) *> rr).
Proof.
  intros Sum Nk Ev A R. set (i := (n - k)%nat). assert (En : n = (i + k)%nat) by lia. set (j := (t + i)%nat). assert (Ep : p = (j + k)%nat) by lia.
  destruct (wide_train i t hb w G Y ltac:(lia) Ev ltac:(rewrite <- En; exact A) R) as (h0 & w0 & G0 & Y0 & e0 & R0 & Ev0 & V0 & Run0). fold j in R0, V0.
  pose proof (q4_pos j) as Qj. pose proof (q4_pos k) as Qk. pose proof (q4_pos p) as Qp. pose proof (q4_pos r) as Qr.
  assert (E4 : q4 p = q4 k * q4 j) by (rewrite Ep, q4_add; ring).
  assert (W : 64 * q4 k <= q4 j) by (change 64 with (q4 3); rewrite <- q4_add; apply Z.pow_le_mono_r; lia).
  assert (Q64 : 64 <= q4 p) by (change 64 with (q4 3); apply Z.pow_le_mono_r; clear - Ep KP; lia).
  pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ Qj) K0) as N0.
  assert (exists h W G' e, Reg (r + j) h W G' Y0 /\ 8 * q4 k <= 15 * (Y0 - bank h (r + j)) /\ forall l c rr, cfgR l c (reg h0 w0) (tc T *> [S0]^^(N.to_nat G0) *> rr) -[tm]->*
      cfgR l (e + c) (reg h W) (tc T *> [S0]^^(N.to_nat G') *> rr)) as (h & W1 & G1 & e1 & (_ & LW & G6 & EW) & Low1 & Run1).
  { destruct (Z_le_gt_dec (8 * q4 k) (15 * (Y0 - bank h0 (r + j)))) as [L|L]; [exists h0, w0, G0, 0%nat; split; [exact R0|]; split; [exact L|intros; apply evstep_refl]|].
    destruct h0; [|cbn [bank] in L; lia]. rewrite bank_add in L. cbn [bank] in L. set (D := K - 15 * q4 (S r)).
    assert (E : 15 * (Y0 - q4 j * q4 (S r)) = 8 * q4 k + q4 j * D) by (unfold D; rewrite Z.mul_sub_distr_l; lia).
    assert (M0 : q4 j * D <= - q4 j) by (destruct (grid (q4 j) D Qj) as [J|[J|J]]; clear - E L Qj Qk J; lia).
    destruct (turn T (r + j) w0 G0 Y0 HT ltac:(lia) R0) as (W1 & G1 & e1 & R1 & _ & Run1).
    { change (q4 (S (r + j))) with (bank true (r + j)). rewrite bank_add. cbn [bank]. lia. }
    exists false, W1, G1, e1. split; [exact R1|]. split; [cbn [bank]; lia|exact Run1]. }
  destruct (low_train T h HT k (r + j) W1 G1 Y0 ltac:(lia) Ev0 Low1 ltac:(split; [exact LW|]; split; [lia|exact EW])) as (w2 & G2 & Y2 & e2 & A2 & Ev2 & V2 & P2 & Run2).
  replace (k + (r + j))%nat with (r + p)%nat in * by lia.
  destruct (settled T (r + p) h w2 G2 Y2 HT ltac:(lia) Ev2 P2 A2) as (X & d & e3 & Hd & LX & NoB & P & EX & Run3).
  assert (V : 15 * (Ew X + bank h (r + p)) = q4 p * K + 30 * Z.of_nat d - 22).
  { rewrite EX. replace (15 * (q4 k * Y0)) with (q4 k * (8 * q4 k + q4 j * K)) in V2 by (rewrite <- V0; ring). rewrite E4. lia. }
  clear V0 V2 EX P2 Low1 A N0. pose proof (Ew_ub X) as U. rewrite LX in U. rewrite bank_add in V.
  destruct (lin3c1_entry.Ew_mod4 X) as [x Ex].
  assert (Lo : q4 p * (K - 15 * bank h r) = 15 * Ew X + 22 - 30 * Z.of_nat d) by (rewrite Z.mul_sub_distr_l; lia).
  assert (Up : q4 p * (60 * q4 r + 15 * bank h r - K) = 15 * (q4 (S (r + p)) - Ew X) - 22 + 30 * Z.of_nat d).
  { change (q4 (S (r + p))) with (bank true (r + p)). rewrite bank_add. cbn [bank]. rewrite (q4S r), Z.mul_sub_distr_l, Z.mul_add_distr_l. lia. }
  exists h, X, d, (e3 + (e2 + (e1 + e0)))%nat. cbv zeta. split; [exact Hd|]. split; [exact LX|]. split; [exact NoB|]. split; [rewrite bank_add; exact V|]. split; [|split].
  - destruct (grid (q4 p) (K - 15 * bank h r) Qp) as [J|[J|J]]; rewrite Lo in J; clear - J P Ex Hd Q64; lia.
  - destruct (grid (q4 p) (60 * q4 r + 15 * bank h r - K) Qp) as [J|[J|J]]; rewrite Up in J; clear - J U Ex Hd Q64; lia.
  - intros l c rr. rewrite En at 1. eapply evstep_trans; [exact (Run0 l c rr)|]. eapply evstep_trans; [exact (Run1 l _ _)|]. eapply evstep_trans; [exact (Run2 l _ _)|].
    rewrite <- !Nat.add_assoc. exact (Run3 l _ rr).
Qed.
Lemma wide_end : 1000 * Z.of_nat (r + p) + 10000 <= q4 p.
Proof.
  assert (W : 64 * (q4 k * q4 k) <= q4 p) by (change 64 with (q4 3); rewrite <- !q4_add; apply Z.pow_le_mono_r; lia).
  assert (31 <= Z.of_nat p \/ Z.of_nat p <= 30) as [B|B] by lia; [|].
  - pose proof (Z.mul_le_mono_nonneg (10 * Z.of_nat p + 21) (q4 k) (10 * Z.of_nat p + 21) (q4 k) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as S. nia.
  - pose proof (Z.mul_le_mono_nonneg (10 * Z.of_nat p + 21) (q4 k) (10 * Z.of_nat p + 21) (q4 k) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as S. nia.
Qed.
End Fall.
(* the same register in the count of its family *)
Lemma reg_index M hb w : okG w -> length w = M -> exists s,
  (s <= 2 * LpN M)%N /\ enc (phiO M (N.to_nat s)) = reg hb w /\ lin3r13_psi.psi (FO M tE) s = Ew w + bank hb M - (4 * Z.of_nat M + 9).
Proof.
  intros K L. exists (stOf M hb (idx w)). destruct (reg_phi M hb w K L) as [A _]. rewrite (proj1 (phiFN_O _ _)) in A.
  pose proof (lin3e17_law.LpN_Z M) as Q. pose proof (proj1 (proj2 (okG_blk _ K))) as R. rewrite L in R.
  assert (S : stOf M hb (idx w) = (idx w + (if hb then 1 + LpN M else 1))%N) by (unfold stOf, offR; destruct hb; cbn [isOdd levF regN N.eqb Pos.eqb]; lia).
  split; [rewrite S; destruct hb; lia|]. split; [exact A|].
  pose proof (reg_cells hb w) as C. rewrite <- A, <- phiON_eq, N2Nat.id in C. pose proof (idx3 w (okG_fex _ K)) as I. rewrite L in I, C.
  rewrite lin3e16_child.psiO_cells. unfold lin3e16_child.cO. rewrite C, S. unfold bank. destruct hb; cbn [hdd]; lia.
Qed.
(* All cells of a run through a train and the object o behind it, up to a word that has settled in the next c blanks. *)
Lemma fall_cells n T T' (o : list sym) hb w (G : N) e hd' Z c : (1 <= n)%nat -> hok hd' = true ->
  (forall l q rr, cfgR l q (reg hb w) (tc T *> [S0]^^(N.to_nat G) *> trainR (dts n) (o *> [S0]^^c *> rr)) -[tm]->* cfgR l (e + q) (regP hd' Z) (tc T' *> rr)) ->
  Z.of_nat e + Z.of_N (cellsW Z) + 6 * Z.of_nat (length Z) + hv hd' + 3 * Z.of_nat (length hd') + Z.of_nat (length (tc T')) =
    Z.of_N (cellsW w) + 6 * Z.of_nat (length w + n) + Z.of_nat (hdd hb) + 9 + Z.of_nat (length (tc T)) + Z.of_N G + Z.of_N (qK (n - 1)) + Z.of_nat (length o) + Z.of_nat c.
Proof.
  intros N1 HH Go. pose proof (lin3b1_jump.conserve_R 0 (reg hb w) (tc T ++ [S0]^^(N.to_nat G) ++ trainL (dts n) ++ o ++ [S0]^^c) (e + 0) (regP hd' Z) (tc T')
    ltac:(intros l rr; rewrite !Str_app_assoc, <- trainR_L; exact (Go l 0%nat rr))) as Q.
  destruct n as [|n]; [lia|]. pose proof (train_cells n) as TC. rewrite <- trainL_len, dts_dtsN in TC. replace (S n - 1)%nat with n by lia.
  rewrite !length_app, !lpow_length, reg_cells, (regP_cells _ _ HH) in Q. assert (0 <= hv hd') by (destruct hd' as [|? [|]]; cbn [hv]; lia).
  change (length [S0]) with 1%nat in Q. clear - Q TC H. lia.
Qed.
(* What the tail t1 makes of the word behind the train. There it reads the end of the train and becomes the shorter register of the word W, which settles in the
   first c blanks behind the train. The price determines the value of W, and its cells and the counter m have a fixed sum: the value falls by c as the gap does,
   and the cells grow by c. A merge, a fresh register and a shorter child read their end here. *)
Definition Shorter (n M : nat) hb w (G : N) (Y : Z) : Prop :=
  exists W (c : N), okG W /\ length W = (M + n + 3)%nat /\ (c <= 24 * N.of_nat (M + n) + 72)%N /\ Ew W + Z.of_N c = exitV n M Y + 4 /\
    forall q, exists m, (N.of_nat m + cellsW W = N.of_nat q + cellsW w + N.of_nat (hdd hb) + G + c + 7 + qK (n - 1))%N /\
      forall g l rr, (c <= g)%N -> cfgR l q (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> train Long n (N.to_nat g) rr) -[tm]->*
        cfgR l m (enc (fst (phiFN (FE (M + n + 3) tE) (idx W)))) (tc tE *> [S0]^^(N.to_nat (g - c)) *> rr).
(* What the tail tE makes of it: two digits more at the frozen word's end, and an odd register that settles in the first c blanks behind it. *)
Definition Longer (n M : nat) hb w (G : N) (Y : Z) : Prop :=
  exists b W (c : nat) e, let L := (M + n + 2)%nat in okG W /\ length W = L /\ (c <= 4 * L + 4)%nat /\
    Ew W + bank b L + Z.of_nat c = 16 * afterValue n Y - 16 /\
    Z.of_nat e + Z.of_N (cellsW W) + Z.of_nat (hdd b) = Z.of_N (cellsW w) + Z.of_nat (hdd hb) + Z.of_N G + Z.of_N (qK (n - 1)) + Z.of_nat c + 7 /\
    forall l q rr, cfgR l q (reg hb w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (dts n) (cells Short *> [S0]^^c *> rr)) -[tm]->* cfgR l (e + q) (reg b W) (tc t1 *> rr).
Section Behind.
Variables (k p r : nat) (K : Z).
Hypotheses (K1 : (1 <= k)%nat) (KP : (2 * k + 3 <= p)%nat) (RP : (1 <= r <= p + 3)%nat) (Size : 10 * Z.of_nat p + 21 < q4 k) (K0 : 0 <= K).
Variables (n t : nat) (hb : bool) (w : list ps) (G : N) (Y : Z).
Hypotheses (Sum : (t + n = p)%nat) (Nk : (k <= n)%nat) (Ev : (2 | Y)) (A : 15 * Y = 8 * q4 n + q4 t * K) (R : Reg (r + t) hb w G Y).
Lemma after_value : 15 * afterValue n Y = q4 p * K + 8.
Proof. rewrite fall_price. replace (15 * (q4 n * Y)) with (q4 n * (8 * q4 n + q4 t * K)) by (rewrite <- A; ring). rewrite <- Sum, q4_add. ring. Qed.
Theorem fall_long : Shorter n (r + t) hb w G Y.
Proof.
  destruct (fall t1 k p r K (or_intror eq_refl) KP RP Size K0 n t hb w G Y Sum Nk Ev A R) as (b & X & d & e & Hd & LX & _ & V & Lo & Up & Run).
  pose proof (wide_end k p r KP RP Size) as Q. pose proof after_value as AV. clear A Ev Size K0. pose proof (q4_pos (r + p)) as Qp. pose proof (q4S (r + p)) as QS.
  assert (B : bank b (r + p) = q4 (S (r + p)) * (1 - hv [hdd b])) by (destruct b; cbn [bank hdd hv]; lia).
  destruct (lin3e93_nil.endword_t1_Dd_law d [hdd b] X Hd ltac:(destruct b; reflexivity) ltac:(cbn [length]; lia) ltac:(lia)) as (Hd' & Z & k0 & c & _ & LH & KZ & LZ & EZ & C & End).
  { rewrite LX. unfold lin3e90_pair.passes. destruct b; cbn [hdd hv]; lia. }
  destruct Hd' as [|? ?]; [|cbn [length] in LH; lia]. unfold Eh in EZ. rewrite LX in *. unfold lin3e90_pair.passes in C. cbn [hv length] in *.
  assert (Go : forall l q rr, cfgR l q (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (dts n) (cells Long *> [S0]^^c *> rr)) -[tm]->* cfgR l (3 * k0 + e + q) (regP [] Z) (tc tE *> rr)).
  { intros l q rr. eapply evstep_trans; [exact (Run l q _)|]. rewrite <- Nat.add_assoc. exact (End l _ _). }
  assert (LZ' : length Z = (r + t + n + 3)%nat) by lia. exists Z, (N.of_nat c). split; [exact KZ|]. split; [exact LZ'|]. split; [lia|]. split.
  - unfold exitV. replace (r + t + n)%nat with (r + p)%nat by lia. rewrite B in V. rewrite QS in *. destruct b; cbn [hdd hv] in *; lia.
  - intro q. exists (3 * k0 + e + q)%nat. split.
    + pose proof (fall_cells n _ _ _ _ _ _ _ [] _ _ ltac:(lia) eq_refl Go) as C0. pose proof (proj1 (proj2 R)) as Lw. cbn [length tc hv cells Dd] in C0. lia.
    + intros g l rr Hg. rewrite (lin3e49_te.regET_phi _ _ KZ LZ'). unfold train. replace (N.to_nat g) with (c + N.to_nat (g - N.of_nat c))%nat by lia. rewrite zeros_add. exact (Go l q _).
Qed.
Theorem fall_short : Longer n (r + t) hb w G Y.
Proof.
  destruct (fall tE k p r K (or_introl eq_refl) KP RP Size K0 n t hb w G Y Sum Nk Ev A R) as (b & X & d & e & Hd & LX & _ & V & Lo & Up & Run).
  pose proof (wide_end k p r KP RP Size) as Q. pose proof after_value as AV. clear A Ev Size K0.
  assert (exists x, lin3e88_pure.pg (2 * d) = Some x /\ edg x = 1 - 2 * Z.of_nat d) as (x & Px & Dx) by (destruct d as [|[|d']]; [exists pC|exists pDp|lia]; split; reflexivity).
  set (W := X ++ [x; pD]). assert (LW : length W = (r + p + 2)%nat) by (unfold W; rewrite length_app, LX; reflexivity).
  assert (EW : Ew W = 16 * Ew X + 16 - 32 * Z.of_nat d) by (unfold W; rewrite Ew_app; cbn [Ew length edg]; rewrite Dx; change (q4 2) with 16; change (q4 1) with 4; lia).
  assert (B : bank b (r + p + 2) = 16 * bank b (r + p)) by (destruct b; cbn [bank]; [change 16 with (q4 2); rewrite <- q4_add; f_equal; lia|reflexivity]).
  assert (B0 : 0 <= bank b (r + p)) by (destruct b; cbn [bank]; [apply Z.lt_le_incl, q4_pos|lia]).
  destruct (tailnorm false t1 (hdd b) W (Forall_inv (lin3e17_word.hdd_le b)) (or_intror eq_refl) ltac:(intros E; rewrite E in LW; cbn [length] in LW; lia)) as (h & Z & k0 & c & Hh & KZ & LZ & VZ & C & End).
  { intros _. rewrite EW. lia. }
  rewrite LW, bank_4 in *. destruct (digit_hdd h Hh) as (b2 & ->). rewrite bank_4 in VZ.
  assert (Go : forall l q rr, cfgR l q (reg hb w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (dts n) (cells Short *> [S0]^^c *> rr)) -[tm]->* cfgR l (3 * k0 + e + q) (reg b2 Z) (tc t1 *> rr)).
  { intros l q rr. eapply evstep_trans; [exact (Run l q _)|]. unfold cells. change (reg b X) with (regP [hdd b] X). rewrite (lin3e88_pure.pure_end false [hdd b] X (2 * d) x l (e + q) _ Px).
    rewrite <- Nat.add_assoc. exact (End l _ _). }
  exists b2, Z, c, (3 * k0 + e)%nat. cbv zeta. replace (r + t + n + 2)%nat with (r + p + 2)%nat by lia. split; [exact KZ|]. split; [exact LZ|]. split; [lia|]. split; [lia|]. split; [|exact Go].
  pose proof (fall_cells n _ _ _ _ _ _ _ [hdd b2] _ _ ltac:(lia) ltac:(destruct b2; reflexivity) Go) as C0. pose proof (proj1 (proj2 R)) as Lw. cbn [length tc hv cells Db] in C0. lia.
Qed.
End Behind.
(* A merge, a fresh register and a child: an even price of at least 8/15 of the train. *)
Theorem long_fall n M hb w G Y : (11 <= n)%nat -> (1 <= M <= n + 3)%nat -> (2 | Y) -> 8 * q4 n <= 15 * Y -> Reg M hb w G Y -> Shorter n M hb w G Y /\ Longer n M hb w G Y.
Proof.
  intros N11 MN Even Low R. destruct (half_long n N11) as (k & (K2 & KN) & Size). rewrite <- (Nat.add_0_r M) in R |- *.
  assert (A : 15 * Y = 8 * q4 n + q4 0 * (15 * Y - 8 * q4 n)) by (change (q4 0) with 1; ring).
  split; [apply (fall_long k n M (15 * Y - 8 * q4 n))|apply (fall_short k n M (15 * Y - 8 * q4 n))]; (exact A || exact R || exact Even || lia).
Qed.
