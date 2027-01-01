(* The word of a register that has fallen through a train of an early level, and the pass that it makes over the next marker. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require digit_pass child_behind_parent digit_sum fall_early machine_rules raw_register register_cost register_head register_jump
 register_round start_train_cross sweep_round sweep_tape tape_walk word_block word_cell_count word_value.
From L3 Require Import child_collision digit_repair frozen_word row_visit register_size.
Import sweep_round register_jump fall_early machine_rules sweep_tape register_round digit_pass child_collision child_collision_stack word_block
 register_cost contact_child_words child_behind_parent word_value digit_repair digit_sum.
Import raw_register.
Local Open Scope nat_scope.
(* What is known of a block on the left side: it is a row of digits that some register has pushed, twice its weight is V, and it stands on B cells. *)
Definition Row (q w : nat) (V B : Z) (st : list nat) : Prop := exists D N, st = stk (1 :: D) ++ [0; N] /\ Z.of_nat (kc st) = B /\
  Inv D /\ length D = 2 * q + 1 + w /\ (2 * fs D = V)%Z.
(* The digits D in front of c blanks: how many passes read the blanks that come in fours, and the stack at the last c mod 4. *)
Fixpoint await (f c : nat) (D : list nat) : nat * list nat :=
  match f with O => (0, []) | S f' => match dsc [] D with
    | DTurn D' => let '(j, K) := await f' c D' in (S j, K)
    | DEnd K => if c <? 4 then (0, K) else match K with 0 :: b :: K' => let '(j, K1) := await f' (c - 4) (rev (0 :: S b :: K')) in (S j, K1) | _ => (0, K) end
    | DFail => (0, []) end end.
(* If the value pays for the blanks, every reading takes four of them: the value is even on the stack, so its first digit is 0. *)
Lemma waits f : forall c D, dsum D + c < f -> Inv D -> 2 <= length D -> (2 * fs D mod 4 = 0)%Z -> (Z.of_nat c <= 2 * fs D)%Z ->
  exists j D' K, await f c D = (j, K) /\ pass_to j (4 * (c / 4)) D D' /\ dsc [] D' = DEnd K /\ dsum K = dsum D' /\ AK K /\
    st K = (fs D - 2 * Z.of_nat (c / 4), snd (fin D) + 2 * Z.of_nat (c / 4))%Z /\ length K = length D /\ length D' = length D.
Proof.
  induction f as [|f IH]; intros c D F I L M C; [lia|]. cbn [await]. pose proof (scan D [] (conj Logic.I I)) as Sc. cbn [st length dsum] in Sc. fold (fin D) in Sc.
  destruct (dsc [] D) as [D1|K|] eqn:E; [| |contradiction].
  - destruct Sc as (I1 & V & L1 & U & _). assert (V1 : fs D1 = fs D) by (unfold fs; rewrite V; reflexivity).
    destruct (IH c D1 ltac:(lia) I1 ltac:(lia) ltac:(rewrite V1; exact M) ltac:(rewrite V1; exact C)) as (j & D' & K & -> & P & Q). rewrite V1, V in Q. replace (length D1) with (length D) in Q by lia.
    exists (S j), D', K. split; [reflexivity|]. split; [apply (passS j _ 0 D D1 D'); [unfold dfull; rewrite E; reflexivity|exact P]|exact Q].
  - destruct Sc as (A & V & L1 & U & _). destruct (Nat.ltb_spec c 4) as [Lc|Lc].
    + exists 0, D, K. rewrite (Nat.div_small c 4 Lc). split; [reflexivity|]. split; [constructor|]. split; [exact E|]. split; [exact U|]. split; [exact A|]. split; [rewrite V; unfold fs; destruct (fin D); cbn [fst snd]; f_equal; lia|]. split; [exact L1|reflexivity].
    + pose proof (end_bit [] D) as B. destruct K as [|z [|b K]]; cbn [length] in L1; [lia|lia|]. specialize (B z (b :: K) ltac:(intros ->; cbn in L; lia) E).
      assert (V0 : fst (st (z :: b :: K)) = fs D) by (rewrite V; reflexivity). cbn [st] in V0. unfold digit_sum.step in V0. destruct (st K) as [s t] eqn:EK. cbn [fst snd] in V0. assert (z = 0) as -> by lia.
      assert (A1 : AK (0 :: S b :: K)) by (apply AK_end0; [exact A|cbn [st]; rewrite EK; unfold digit_sum.step; cbn [fst snd]; lia]).
      destruct (J_unzip (0 :: S b :: K) [] (conj A1 Logic.I)) as [I1 W]. rewrite app_nil_r in I1, W. cbn [stD] in W. set (D1 := rev (0 :: S b :: K)) in *.
      assert (V1 : fin D1 = (fs D - 2, snd (fin D) + 2)%Z) by (rewrite W, st_end0, V; reflexivity). assert (V2 : fs D1 = (fs D - 2)%Z) by (unfold fs at 1; rewrite V1; reflexivity).
      assert (L2 : length D1 = length D) by (unfold D1; rewrite length_rev; cbn [length]; lia). assert (U1 : dsum D1 = S (dsum D)) by (unfold D1; rewrite dsum_rev; cbn [dsum] in *; lia).
      destruct (IH (c - 4) D1 ltac:(lia) I1 ltac:(lia) ltac:(rewrite V2; lia) ltac:(rewrite V2; lia)) as (j & D' & K1 & -> & P & E1 & U2 & A2 & V3 & L3 & L4).
      assert (Q : c / 4 = S ((c - 4) / 4)) by (clear - Lc; replace c with (1 * 4 + (c - 4)) at 1 by lia; rewrite Nat.div_add_l by lia; reflexivity). rewrite V2, V1 in V3. cbn [snd] in V3.
      exists (S j), D', K1. split; [reflexivity|]. split; [replace (4 * (c / 4)) with (4 + 4 * ((c - 4) / 4)) by lia; apply (passS j _ 4 D D1 D'); [unfold dfull; rewrite E; reflexivity|exact P]|].
      split; [exact E1|]. split; [exact U2|]. split; [exact A2|]. split; [rewrite V3, Q; clear; f_equal; lia|lia].
Qed.
(* The digits of the block: the stack, and the last digit of it with the b blanks in front of the word *)
Definition blockD (b : nat) (K : list nat) : list nat := match K with _ :: s :: K' => rev K' ++ [b / 2 + s; b / 2; b mod 2] | _ => [] end.
Definition block (D : list nat) (G n : nat) : list nat := let '(j, K) := await (S (dsum D + G)) G D in stk (1 :: blockD (G mod 4) K) ++ [0; 3 + (3 * j + n)].
Lemma kc_stk D : kc (stk D) = dsum D + 3 * length D.
Proof. induction D as [|d D IH]; [reflexivity|]. unfold stk in *. cbn [map rev dsum length]. rewrite kc_app, IH. cbn [kc]. lia. Qed.
(* THE BLOCK that a register leaves on the left side when it meets a frozen word behind G blanks. Of its digits only the value, the length and the number of cells
   enter: the contact reflects the value that is left and adds one digit. *)
Theorem push P D G n q e : 1 <= P -> Inv D -> length D = 2 * q + e -> 1 <= q -> (2 * fs D mod 4 = 0)%Z -> (Z.of_nat G <= 2 * fs D)%Z ->
  Row q e (4 * 2 ^ Z.of_nat (length D) - 4 - 2 * (2 * fs D - Z.of_nat G)) (Z.of_nat (n + G + dsum D + 3 * length D + 12)) (block D G n) /\
  forall l r, cfgR l n (enc (2 :: D)) ([S0]^^G *> WOv (S P) *> [S0]^^(debc P) *> r) -[tm]->+ cfgR (ls l (block D G n)) 2 (regP [0%nat] (wFresh P)) r.
Proof.
  intros HP I L Q M C. unfold block. destruct (waits _ G D (Nat.lt_succ_diag_r _) I ltac:(lia) M C) as (j & D' & K & -> & Pass & E & U & A & V & L1 & L2).
  destruct (passes_run false tE [] (Forall_nil _) _ _ _ _ Pass (or_intror (or_introl eq_refl)) D 0 (Nat.le_0_l _) eq_refl) as (D1 & lo & E1 & _ & Run). cbn [bodyD] in E1. subst D1.
  pose proof (Nat.div_mod_eq G 4) as EG. pose proof (Nat.mod_upper_bound G 4 ltac:(lia)) as Hg. set (m := G / 4) in *. set (g := G mod 4) in *. clearbody m g.
  destruct (sums D I) as (P1 & P2 & P3). change (fst (fin D)) with (fs D) in *.
  pose proof (end_bit [] D') as B. destruct K as [|z [|s K]]; cbn [length] in L1; [lia|lia|]. specialize (B z (s :: K) ltac:(intros ->; cbn in L2; lia) E).
  assert (z = 0) as ->. { apply (f_equal fst) in V. cbn [st] in V. unfold digit_sum.step in V. cbn [fst snd] in V. lia. }
  split.
  - exists (blockD g (0 :: s :: K)), (3 + (3 * j + n)). split; [reflexivity|]. split; [|].
    + pose proof (conserve_R n (enc (2 :: D)) ([S0]^^(4 * m)) (3 * j + n) (enc (2 :: D')) [] (fun l r => Run l n r)) as Cn. rewrite lpow_length, !rl_enc in Cn. cbn [dsum length] in Cn, U.
      rewrite kc_app, kc_stk. cbn [blockD dsum length kc]. rewrite word_cell_count.dsum_app, length_app, dsum_rev, length_rev. cbn [dsum length].
      clear - Cn U L1 L2 EG Hg. destruct g as [|[|[|[|]]]]; [| | | |lia]; cbn [Nat.div Nat.modulo Nat.divmod fst snd Nat.sub]; lia.
    + destruct A as (_ & A1 & A2). pose proof (stack_sums K [g / 2 + s; g / 2; g mod 2]) as J.
      destruct (st K) as [x y] eqn:EK. cbn [st] in V. rewrite EK in V. unfold digit_sum.step in V. cbn [fst snd] in V, A1.
      assert (V1 : (fs D - 2 * Z.of_nat m = 2 * (1 - Z.of_nat s + 2 * x))%Z) by (apply (f_equal fst) in V; cbn [fst] in V; lia).
      assert (V2 : (snd (fin D) + 2 * Z.of_nat m = 1 + 2 * (Z.of_nat s + 2 * y))%Z) by (apply (f_equal snd) in V; cbn [snd] in V; lia). clear V.
      destruct J as [J1 J2].
      { split; [exact A2|]. clear - A1 V1 V2 P2 EG C Hg. destruct g as [|[|[|[|]]]]; [| | | |lia]; cbn [Nat.div Nat.modulo Nat.divmod fst snd Nat.sub Nat.add]; crunch. }
      cbn [blockD]. split; [exact J1|]. split; [rewrite length_app, length_rev; cbn [length]; lia|]. rewrite J2.
      clear - V1 V2 P3 EG L1 Hg. destruct g as [|[|[|[|]]]]; [| | | |lia]; cbn [Nat.div Nat.modulo Nat.divmod fst snd Nat.sub Nat.add]; totals; lia.
  - intros l r. replace ([S0]^^G) with ([S0]^^(4 * m + g)) by (f_equal; lia). rewrite zeros_add. eapply evstep_progress_trans; [exact (Run l n _)|].
    pose proof (dsc_under [1] D' []) as W. rewrite E in W. pose proof (debc_eq P HP) as Db. unfold WP in Db. rewrite (WP_split P HP) in Db.
    pose proof (collide g l (3 * j + n) D' _ _ _ _ _ _ r ltac:(lia) W Db) as Go. rewrite WOv_D7, (Vpl_head P HP).
    replace (stk (1 :: blockD g (0 :: s :: K))) with (ends g (2 + s) ++ sk (K ++ [1])); [rewrite <- app_assoc; exact Go|].
    rewrite sk_stk, rev_app_distr. cbn [rev app blockD]. change (1 :: rev K ++ ?F) with ((1 :: rev K) ++ F). unfold stk. rewrite map_app, rev_app_distr. f_equal. clear - Hg.
    destruct g as [|[|[|[|]]]]; try lia; cbn [ends map rev app Nat.div Nat.modulo Nat.divmod fst snd Nat.sub Nat.add]; repeat f_equal; lia.
Qed.
(* A ROW IS A REGISTER. In front of X blanks it is the register with its value less X, and the cells are all counted. Its digits need no repair:
   the head walks back over them, and they are read again at once, after two blanks if the value is 2 modulo 4. *)
Theorem row_rep q w V B st X : 1 <= q -> w <= 1 -> Row q w V B st -> 2 <= X ->
  let s := (register_state.KE, repeat 0 w, q, (V - Z.of_nat w * register_size.p4 (S q) - Z.of_nat X)%Z) in exists x n G,
  raw_register.Rep s x (N.of_nat G) /\ X <= G + 2 /\ (Z.of_nat (n + raw_register.clS s x + G + 1) = B + Z.of_nat X)%Z /\
  forall l r, row_visit.ready (ls l st) ([S0]^^X *> r) -[tm]->* raw_register.cfgS s x l n ([S0]^^G *> r).
Proof.
  intros Q W (D & N & -> & <- & I & L & F) HX s. destruct (sums D I) as (P0 & _). fold (fs D) in P0.
  destruct (raw_register.eats (2 * q + w) 2 (Z.to_nat (V mod 4)) D ltac:(lia) I ltac:(lia) ltac:(lia) ltac:(lia)) as (j & D1 & Pass & I1 & L1 & V1).
  destruct (passes_run false tE [] (Forall_nil _) _ _ _ _ Pass (or_intror (or_introl eq_refl)) D 0 (Nat.le_0_l _) eq_refl) as (D2 & lo & E & Lo & Run).
  cbn [bodyD] in E. subst D2. set (c := Z.to_nat (V mod 4)) in *. assert (C : c <= 2) by (unfold c; lia).
  assert (Go : forall l r, row_visit.ready (ls l (stk (1 :: D) ++ [0; N])) ([S0]^^X *> r) -[tm]->* raw_register.cfgS s (D1, lo) l (3 * j + N) ([S0]^^(X - c) *> r)).
  { intros l r. rewrite tape_walk.ls_append. replace X with (c + (X - c)) at 1 by lia. rewrite zeros_add.
    eapply evstep_trans; [exact (fall_free.walk_digits (sweep_tape.base l N) (1 :: D) _ ltac:(discriminate))|exact (Run l _ _)]. }
  exists (D1, lo), (3 * j + N), (X - c). split; [|split; [lia|split; [|exact Go]]].
  - split; [destruct w as [|[|]]; [reflexivity|reflexivity|lia]|]. split; [exact Q|].
    assert (A : raw_register.whole (repeat 0 w) q (V - Z.of_nat w * register_size.p4 (S q) - Z.of_nat X + Z.of_N (N.of_nat (X - c))) = (V - Z.of_nat c)%Z)
      by (unfold raw_register.whole; rewrite repeat_length; lia).
    rewrite A. split; [unfold c; lia|]. split; [|unfold raw_register.val, raw_register.dig; cbn [fst snd register_state.isV bodyD]; lia].
    split; [exact Lo|]. split; [|exact I1]. unfold raw_register.dig. cbn [fst snd register_state.isV bodyD]. rewrite repeat_length. lia.
  - pose proof (conserve_CHr (stk (1 :: D) ++ [0; N]) [Tp] ([S0]^^X) [0; 3 * j + N] (enc (2 :: D1)) ([S0]^^(X - c)) Go) as K. rewrite !lpow_length in K.
    change (kc [0; 3 * j + N]) with (S 0 + (S (3 * j + N) + 0)) in K. change (rl [Tp]) with 1 in K. unfold raw_register.clS, s. cbn [raw_register.kindS fst snd register_state.isV tipD register_state.kT tlen tc length] in *. lia.
Qed.
Local Open Scope N_scope.
(* The register behind a train is known by its value only. When it has used settle q blanks it is the first word of the family with the value that is left. *)
Definition settle (q : nat) : N := 24 * N.of_nat q + 44.
Definition landed (q : nat) (V : Z) : list ps :=
  match find (fun r => (Ew (blk q r) =? V)%Z) (seq 0 (Lp q)) with Some r => blk q r | None => [] end.
(* The words of a size take every value that is a multiple of 4, from the lowest on. *)
Lemma first_word P V : (V mod 4 = 0)%Z -> (Ew (blk P 0) <= V)%Z -> forall n, (n < Lp P)%nat ->
  (exists rho, (rho <= n)%nat /\ Ew (blk P rho) = V /\ forall r, (r < rho)%nat -> (Ew (blk P r) < V)%Z) \/ forall r, (r <= n)%nat -> (Ew (blk P r) < V)%Z.
Proof.
  intros M Lo. induction n as [|n IH]; intro N.
  - destruct (Z.eq_dec (Ew (blk P 0)) V) as [E|E]; [left; exists 0%nat; repeat split; [lia|exact E|lia]|right]. intros r R. replace r with 0%nat by lia. lia.
  - destruct (IH ltac:(lia)) as [(rho & A & B)|Low]; [left; exists rho; split; [lia|exact B]|]. pose proof (Low n (Nat.le_refl n)) as Ln.
    destruct (rnd_blk P (S n) N) as [e R]. destruct (rnd_law _ _ _ _ R) as (_ & E & _). unfold predw in E. cbn [Nat.eqb b2z] in E. replace (S n - 1)%nat with n in E by lia.
    destruct (Ew_mod4 (blk P n)) as [k K]. assert (Le : (Ew (blk P (S n)) <= V)%Z) by (clear - E Ln K M; destruct e; cbn [b2z] in E; lia).
    destruct (Z.eq_dec (Ew (blk P (S n))) V) as [D|D]; [left; exists (S n); repeat split; [lia|exact D|intros r Hr; apply Low; lia]|right].
    intros r Hr. destruct (Nat.eq_dec r (S n)) as [->|]; [clear - Le D; lia|apply Low; lia].
Qed.
Theorem lands q g V B l rr X : settle q <= g -> (V mod 4 = 0)%Z -> leaves q V B X -> let W := landed q (V + 4 - Z.of_N (settle q)) in
  length W = q /\ Ew W = (V + 4 - Z.of_N (settle q))%Z /\ exists n, (Z.of_nat n + Z.of_N (cellsW W) = B + 3 + Z.of_N (settle q))%Z /\ X g l rr -[tm]->* cfgR l n (regP [] W) ([S0]^^(N.to_nat (g - settle q)) *> rr).
Proof.
  intros G M4 Lv W. assert (V4 : (Z.of_N (settle q) <= V)%Z) by (pose proof (proj1 Lv); unfold settle; lia).
  destruct (leaves_word Lv (g := g) ltac:(unfold settle in G; lia)) as (w & n & H & Kw & L & Fee & EV & C & Run). specialize (Run l rr).
  destruct (word_value.Ew_mod4 w) as [y Ey]. set (F := settle q) in *.
  assert (U4 : exists m, (1 <= m)%nat /\ F + H = g + 4 * N.of_nat m) by (exists (N.to_nat ((F + H - g) / 4)); unfold F, settle; lia).
  destruct U4 as (m & M1 & Em). assert (Le : g + 4 <= F + H) by lia. clearbody F. assert (NE : w <> []) by (intros ->; cbn in EV; lia).
  assert (Hit : exists r, (r < Lp q)%nat /\ W = blk q r /\ Ew (blk q r) = (V + 4 - Z.of_N F)%Z).
  { destruct (ix_ok w Kw) as [R Eb]. rewrite L in R, Eb. unfold W, landed. destruct (find _ _) as [r|] eqn:Hit.
    - apply find_some in Hit as [I T]. apply in_seq in I. exists r. split; [lia|]. split; [reflexivity|apply Z.eqb_eq, T].
    - exfalso. assert (Low : (Ew (blk q 0) < 0)%Z) by (destruct q; [destruct w; [destruct (NE eq_refl)|discriminate L]|exact (Ew_Dp _)]).
      destruct (first_word q (V + 4 - Z.of_N F) ltac:(lia) ltac:(lia) (Z.to_nat (ix w)) ltac:(lia)) as [(r & A & Br & _)|No]; [|specialize (No _ (Nat.le_refl _)); rewrite Eb in No; lia].
      pose proof (find_none _ _ Hit r ltac:(apply in_seq; lia)) as T. cbv beta in T. apply Z.eqb_neq in T. exact (T Br). }
  destruct Hit as (r & Hr & -> & Er). destruct (word_ix q r Hr) as [Kr _]. pose proof (blk_len q r) as Lr.
  destruct (start_train_cross.jump_word false tE [] [] w (blk q r) H (g - F) (or_introl eq_refl) NE
    eq_refl eq_refl eq_refl Kw Kr ltac:(lia) ltac:(unfold register_head.Eh; rewrite Er; cbn [register_head.hv]; lia) ltac:(lia)) as (d & Ed & Go). cbn [register_head.hc] in Ed.
  split; [exact Lr|]. split; [exact Er|]. exists (d + n)%nat. split; [lia|]. exact (evstep_trans _ _ _ _ Run (Go l n rr)).
Qed.
