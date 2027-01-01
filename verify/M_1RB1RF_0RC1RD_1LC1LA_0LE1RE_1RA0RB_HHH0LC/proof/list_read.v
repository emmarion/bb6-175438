(* A register walks over the list of gaps of a level and leaves one word at each gap; the words fall into pairs. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require price_left register_end child_cost fall_early_word.
From L3 Require Import frozen_word row_visit.
Import ListNotations.
Import register_state register_jump word_block size_level size_costs register_round register_head machine_rules sweep_tape sweep_round
 child_behind_parent register_cost row_visit register_cells register_end fall_early_word.
Local Open Scope Z_scope.
(* THE GAPS OF THE LIST. All numbers of a list are polynomials in A = 2 ^ pK and u = 4 ^ ka. Each gap is 16 times the one before and dK more. *)
Fixpoint GK (ka i : nat) : Z := match i with O => (1388 + 480 * p4 ka) * 2 ^ pK ka + 61 - 29 * Z.of_N (lK ka) | S j => 16 * GK ka j + dK ka end.
Lemma GK_S ka i : GK ka (S i) = 16 * GK ka i + dK ka.
Proof. reflexivity. Qed.
Section Kappa.
Variable ka : nat.
Local Notation l := (Z.of_N (lK ka)).
Local Notation A := (2 ^ pK ka).
Lemma PZ : Z.of_nat (P0K ka) = 23 * l + 4.
Proof. exact (pK_l ka). Qed.
Lemma A_square : p4 (S (P0K ka)) = 4 * (A * A).
Proof. rewrite fourS, p4_eq, <- Z.pow_mul_l by lia. reflexivity. Qed.
Lemma A_u : 32768 * p4 ka <= A.
Proof.
  pose proof (pK_l ka). pose proof (lK_lin ka). pose proof (LpN_pos (ka - 1) : (1 <= lK ka)%N). rewrite !p4_eq. change 32768 with (2 ^ 15). change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r, <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia.
Qed.
Hypothesis Hk : (3 <= ka)%nat.
Lemma lZ : 21 <= l.
Proof. unfold lK. pose proof (size_costs.LpN_ge21 (ka - 1) ltac:(lia)). lia. Qed.
(* One closed form for all of them. The factor cqK * 16 ^ i is the moving part of fifteen times the price of a visit. *)
Theorem GK_form i : 5 * GK ka i + 20 * A + 505 * l + 163 = (20 * A + 1) * (4 * (cqK ka * 16 ^ Z.of_nat i)).
Proof.
  pose proof (uK_l ka ltac:(lia)) as U. induction i as [|i IH]; cbn [GK].
  - change (16 ^ Z.of_nat 0) with 1. unfold cqK. rewrite U. ring.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. unfold dK. lia.
Qed.
Lemma dK_pos : 0 <= dK ka.
Proof. pose proof (uK_l ka ltac:(lia)). pose proof A_u. unfold dK. lia. Qed.
Lemma GK_low i : 0 <= 1000 * A <= GK ka i.
Proof.
  pose proof (uK_l ka ltac:(lia)) as U. pose proof lZ as L. pose proof A_u as W. pose proof dK_pos. induction i as [|i IH]; cbn [GK].
  - pose proof (Z.mul_le_mono_nonneg_r 1388 (1388 + 480 * p4 ka) A ltac:(lia) ltac:(lia)). lia.
  - lia.
Qed.
End Kappa.
(* The gap i of the list fits in front of the register. *)
Definition fits ka i : Prop := (4*i + 2*ka + 8 <= PbK ka)%nat.
Lemma early_fits ka i : (3 <= ka)%nat -> (i <= 12 * ka + 2)%nat -> fits ka i.
Proof. intros K I. pose proof (PZ ka). pose proof (lK_lin ka). unfold fits, PbK. lia. Qed.
Lemma fits_iff ka i : (3 <= ka)%nat -> fits ka i <-> (i <= listEnd ka)%nat.
Proof.
  intro K. pose proof (PZ ka). pose proof (lK_lin ka). unfold fits, listEnd, PbK in *.
  pose proof (Nat.div_mod_eq (P0K ka - 2*ka - 7) 4). pose proof (Nat.mod_upper_bound (P0K ka - 2*ka - 7) 4 ltac:(lia)). lia.
Qed.
Lemma list_long ka : (3 <= ka)%nat -> (12 * ka + 2 <= listEnd ka)%nat.
Proof. intro K. exact (proj1 (fits_iff ka _ K) (early_fits ka _ K (le_n _))). Qed.
(* The strip has four places for each gap; what is left over depends only on the parity. *)
Lemma strip_length ka : (3 <= ka)%nat -> P0K ka = (4*listEnd ka + 2*ka + (if Nat.even ka then 7 else 9))%nat.
Proof.
  intro K. pose proof (list_long ka K). unfold listEnd in *. unfold P0K, lK in *. replace (ka - 1)%nat with (S (ka - 2)) in * by lia. rewrite LpN_S in *.
  set (x := N.to_nat (23 * (4 * LpN (ka - 2) + 1) + 4)) in *.
  assert (X : x = (92 * N.to_nat (LpN (ka - 2)) + 27)%nat) by (unfold x; lia).
  pose proof (Nat.div_mod_eq (x - 2*ka - 7) 4). pose proof (Nat.mod_upper_bound (x - 2*ka - 7) 4 ltac:(lia)).
  destruct (Nat.even ka) eqn:E.
  - apply Nat.even_spec in E as [h E]. lia.
  - assert (O : Nat.odd ka = true) by (unfold Nat.odd; rewrite E; reflexivity). apply Nat.odd_spec in O as [h O]. lia.
Qed.
Lemma even_level m : Nat.even (S m + 2) = negb (Nat.even m).
Proof. rewrite Nat.add_comm. cbn [Nat.add]. rewrite !Nat.even_succ, Nat.odd_succ, Nat.even_succ. reflexivity. Qed.
(* THE ROOM OF A GAP. A gap that is d places before one that fits is smaller by 16 ^ d. *)
Theorem GK_room ka i d : (3 <= ka)%nat -> fits ka (i + d) -> 16 ^ Z.of_nat d * GK ka i <= 4 * (2 ^ pK ka * 2 ^ pK ka).
Proof.
  intros K F. pose proof (GK_form ka K i) as G. pose proof (lZ ka K) as L. pose proof (uK_l ka ltac:(lia)) as U. pose proof (A_u ka) as AU.
  assert (S : 128 * (p4 ka * (16 ^ Z.of_nat i * 16 ^ Z.of_nat d)) <= 2 ^ pK ka).
  { unfold pK,fits,PbK in *. rewrite ?p4_eq in *. change 4 with (2 ^ 2). change 16 with (2 ^ 4). change 128 with (2 ^ 7). rewrite <- !Z.pow_mul_r, <- !Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  set (D := 16 ^ Z.of_nat d) in *. set (E := 16 ^ Z.of_nat i) in *. set (A := 2 ^ pK ka) in *. assert (0 <= D) by (apply Z.pow_nonneg; lia). assert (0 <= E) by (apply Z.pow_nonneg; lia).
  assert (C : 2 * (cqK ka * (E * D)) <= 63 * (p4 ka * (E * D))) by (rewrite !Z.mul_assoc; do 2 (apply Z.mul_le_mono_nonneg_r; [assumption|]); unfold cqK; lia).
  pose proof (Z.mul_le_mono_nonneg_l (256 * (cqK ka * (E * D))) (63 * A) (20 * A + 1) ltac:(lia) ltac:(lia)) as Q. pose proof (Z.mul_nonneg_nonneg D (20 * A + 505 * Z.of_N (lK ka) + 163) ltac:(lia) ltac:(lia)).
  assert (D * (5 * GK ka i + 20 * A + 505 * Z.of_N (lK ka) + 163) = D * _) by (rewrite G; reflexivity). pose proof (Z.mul_le_mono_nonneg_r 1000 A A ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma GK_top ka i : (3 <= ka)%nat -> fits ka i -> GK ka i <= 2 * p4 (S (P0K ka)) - 3 * Z.of_nat (P0K ka) - 11.
Proof.
  intros K F. rewrite <- (Nat.add_0_r i) in F. pose proof (GK_room ka i 0 K F) as R. rewrite A_square, (PZ ka). change (16 ^ Z.of_nat 0) with 1 in R.
  pose proof (A_u ka). pose proof (lZ ka K). pose proof (uK_l ka ltac:(lia)). pose proof (Z.mul_le_mono_nonneg_r 1 (2 ^ pK ka) (2 ^ pK ka) ltac:(lia) ltac:(lia)). lia.
Qed.
(* The block of the gap i, and the value that the woken register has with the cells it takes. *)
Definition chk ka i : list nat := block (0%nat :: dg (wFresh (P0K ka)) ++ [0%nat]) (Z.to_nat (GK ka i)) 2.
Definition strength ka i : Z := 2 * GK ka i + 6 * Z.of_nat (P0K ka) + 18.
Lemma strength_low ka i : (3 <= ka)%nat -> 64 * Z.of_nat (PbK ka) + 100 <= strength ka i.
Proof.
  intro K. unfold strength, PbK. pose proof (GK_low ka K i). pose proof (lZ ka K). pose proof (A_u ka). pose proof (PZ ka). pose proof (uK_l ka ltac:(lia)). lia.
Qed.
(* The block that the register leaves for the gap i: its value, its width, and the way it is made. *)
Theorem list_push ka i : (3 <= ka)%nat -> fits ka i -> let P := P0K ka in
  Row (S P) 0 (strength ka i) (GK ka i + 7 * Z.of_nat P + 21) (chk ka i) /\
  forall l r, cfgR l 2 (regP [0%nat] (wFresh P)) ([S0]^^(Z.to_nat (GK ka i)) *> WOv (S P) *> [S0]^^(debc P) *> r) -[tm]->+
    cfgR (ls l (chk ka i)) 2 (regP [0%nat] (wFresh P)) r.
Proof.
  intros K F P. pose proof (GK_low ka K i) as Low. unfold chk. set (G := Z.to_nat (GK ka i)). fold P.
  assert (P1 : (1 <= P)%nat) by (unfold P, P0K; lia).
  destruct (fresh_word P P1) as (_ & _ & L & E).
  assert (C : Z.of_N (cellsW (wFresh P)) = Z.of_nat P + 1).
  { destruct (P0K_words ka ltac:(lia)) as (_ & _ & K3). fold P in K3. unfold kapG in K3. unfold wFresh. rewrite K3. lia. }
  pose proof (GK_top ka i K F) as Top. fold P in Top.
  set (D := 0%nat :: dg (wFresh P) ++ [0%nat]). pose proof (fourS P) as Q4.
  pose proof (digit_repair.digit_repair.head_string [0%nat] (wFresh P) eq_refl ltac:(rewrite L; cbn [hv length]; lia)) as I. pose proof (digit_repair.digit_repair.head_sums [0%nat] (wFresh P) eq_refl) as Vd.
  change (fst (digit_sum.fin _)) with (digit_sum.fs D) in Vd. rewrite L in Vd. cbn [hv length] in Vd.
  assert (LD : length D = (2 * S P + 0)%nat) by (unfold D; cbn [length]; rewrite length_app, word_cell_count.dg_len', L; cbn [length]; lia).
  assert (Dd : dsum D = (P + 1)%nat) by (unfold D; cbn [dsum]; rewrite word_cell_count.dsum_app; cbn [dsum]; pose proof (word_cell_count.dsum_dg (wFresh P)); lia).
  destruct (push P D G 2 (S P) 0 P1 I LD ltac:(lia) ltac:(destruct (word_value.Ew_mod4 (wFresh P)) as [m Em]; lia) ltac:(unfold G; lia)) as (R & Run). rewrite Dd in R. split.
  - replace (strength ka i) with (4 * 2 ^ Z.of_nat (length D) - 4 - 2 * (2 * digit_sum.fs D - Z.of_nat G))
      by (rewrite LD; replace (2 * S P + 0)%nat with (2 * P + 1 + 1)%nat by lia; rewrite (raw_register.pow_dig P 1 (le_n 1)); unfold strength, G; fold P; lia).
    replace (GK ka i + 7 * Z.of_nat P + 21) with (Z.of_nat (2 + G + (P + 1) + 3 * length D + 12)) by (rewrite LD; unfold G; lia). exact R.
  - intros l r. exact (Run l r).
Qed.
(* In front of a wide gap a block is a register again. *)
Theorem list_wake ka i : (3 <= ka)%nat -> fits ka i -> fall_early.leaves (PbK ka) (strength ka i - 4) (GK ka i + Z.of_nat (P0K ka) + 3)
  (fun g l r => ready (ls l (chk ka i)) ([S0]^^(N.to_nat g) *> r)).
Proof.
  intros K F. destruct (list_push ka i K F) as (R & _). pose proof (strength_low ka i K) as Lo. split; [lia|]. intros g Hg s.
  destruct (row_rep (PbK ka) 0 _ _ _ (N.to_nat g) ltac:(unfold PbK; lia) (Nat.le_0_l _) R ltac:(lia)) as (x & n & G & Rx & GG & C & Run).
  replace (strength ka i - Z.of_nat 0 * p4 (S (PbK ka)) - Z.of_nat (N.to_nat g)) with (strength ka i - 4 + 4 - Z.of_N g) in Rx, C, Run by lia. cbn [repeat] in Rx, C, Run. fold s in Rx, C, Run.
  exists x, n, (N.of_nat G). split; [exact Rx|]. split; [lia|]. split; [unfold PbK in *; lia|]. rewrite Nat2N.id. exact Run.
Qed.
(* THE END OF A ROW. In front of a wide gap the row comes back as a register and ends in that gap. The blanks that return do not depend on the gap:
   they are the cells of the row and its value, less 4q + 6. Only the gap behind what it leaves is shorter by what the register needs. *)
Theorem row_ends q w V B st X : (2 <= q)%nat -> (w <= 1)%nat -> Row q w V B st -> (24 * q + 30 <= X)%nat ->
  let s := (KE, repeat 0%nat w, q, V - Z.of_nat w * p4 (S q) - Z.of_nat X) in endNeed s <= 0 ->
  exists y, Z.of_nat y = B + V - 4 * Z.of_nat q - 6 /\
  forall l r, ready (ls l st) ([S0]^^X *> r) -[tm]->+ ready l ([S0]^^y *> endTail s ([S0]^^(Z.to_nat (- endNeed s)) *> r)).
Proof.
  intros Q W R HX s Need. destruct (row_rep q w V B st X ltac:(lia) W R ltac:(lia)) as (x & n & G & Rx & XG & Cn & Run). fold s in Rx, Cn, Run.
  exists (Z.to_nat (B + V - 4 * Z.of_nat q - 6)).
  assert (E : forall l r, exists y, Z.of_nat y = B + V - 4 * Z.of_nat q - 6 /\ raw_register.cfgS s x l n ([S0]^^G *> r) -[tm]->+ ready l ([S0]^^y *> endTail s ([S0]^^(Z.to_nat (- endNeed s)) *> r))).
  { intros l r. destruct (own_end KE _ q _ x (N.of_nat G) Q Rx ltac:(lia) Need l n r) as (y & End & C). rewrite Nat2N.id in End, C. exists y. split; [|exact End].
    unfold endGap, s in C. rewrite repeat_length in C. cbn [tofs] in C. fold s in C. lia. }
  split; [destruct (E 0inf 0inf) as (y & Y & _); lia|]. intros l r. destruct (E l r) as (y & <- & End). rewrite Nat2Z.id.
  exact (evstep_progress_trans _ _ _ _ (Run l _) End).
Qed.
(* So a block ends in front of a wide gap, and what it leaves depends only on the gap that made it. *)
Theorem list_ends ka i g : (3 <= ka)%nat -> fits ka i -> forall l r, let P := P0K ka in let G := Z.to_nat (GK ka i) in
  ready (ls l (chk ka i)) ([S0]^^(2 * G + 9 * P + 25 + g) *> r) -[tm]->+ ready l ([S0]^^(3 * G + 9 * P + 29) *> WOv (S P) *> [S0]^^g *> r).
Proof.
  intros K F l r P G. pose proof (strength_low ka i K) as Lo. pose proof (GK_low ka K i) as Low. assert (Q : PbK ka = S P) by reflexivity. rewrite Q in Lo.
  destruct (P0K_words ka ltac:(lia)) as (K1 & _). unfold kapG in K1. fold P in K1.
  assert (Gz : - endNeed (KE, [], S P, strength ka i - Z.of_nat 0 * p4 (S (S P)) - Z.of_nat (2 * G + 9 * P + 25 + g)) = Z.of_nat g)
    by (unfold endNeed; unfold word_cell_count.Tthr, word_cell_count.k1; rewrite word_top.kapZ_eq; unfold kapG; rewrite K1; unfold strength, G; fold P; lia).
  destruct (row_ends (S P) 0 _ _ _ (2 * G + 9 * P + 25 + g) ltac:(unfold P, P0K; lia) (Nat.le_0_l _) (proj1 (list_push ka i K F)) ltac:(unfold strength in Lo; fold P G in Lo; lia) ltac:(cbn [repeat]; lia)) as (y & Y & End).
  cbn [repeat] in End. rewrite Gz, Nat2Z.id in End. replace y with (3 * G + 9 * P + 29)%nat in End by (unfold strength, G in *; fold P in Y; lia).
  specialize (End l r). unfold endTail, leftBy, freeze_tape in End. cbn [length isV kT tc] in End. replace (S (S (S P - 2)) - 1)%nat with P in End by (unfold P, P0K; lia).
  rewrite (frozen_block.wov_fzB P _ ltac:(unfold P, P0K; lia)). exact End.
Qed.
Local Open Scope nat_scope.
(* The r blocks from the index a on, left of l, and all blocks from a to the end of the list. *)
Definition residual ka a r l := fold_right (fun i L => ls L (chk ka i)) l (seq a r).
Definition leftFrom ka a l := residual ka a (S (listEnd ka)-a) l.
Lemma residual_app ka a p q l : residual ka a (p + q) l = residual ka a p (residual ka (a + p) q l).
Proof. unfold residual. rewrite seq_app, fold_right_app. reflexivity. Qed.
(* The register writes one block for every gap of the list. *)
Theorem visit_loop ka a j : 3 <= ka -> a+j <= S (listEnd ka) -> forall l R, let P := P0K ka in
  cfgR l 2 (regP [0%nat] (wFresh P)) (price_left.memR P 4 (map (fun i => Z.to_nat (GK ka i)) (rev (seq a j))) R) -[tm]->*
  cfgR (residual ka a j l) 2 (regP [0%nat] (wFresh P)) R.
Proof.
  intros K. induction j as [|j IH]; intros A l R P; [apply evstep_refl|].
  rewrite seq_S, rev_app_distr. cbn [rev app map price_left.memR]. replace (S j) with (j + 1) by lia. rewrite residual_app.
  destruct (list_push ka (a + j) K (proj2 (fits_iff ka (a + j) K) ltac:(lia))) as (_ & Go). fold P in Go.
  pose proof (child_cost.debc_K ka K) as D4. fold P in D4. rewrite D4 in Go.
  set (Rest := price_left.memR P 4 _ R). specialize (Go l Rest). rewrite WOv_D7 in Go.
  eapply evstep_trans; [exact (progress_evstep _ _ _ Go)|exact (IH ltac:(lia) _ R)].
Qed.
Lemma left_end ka a n l : a+n=S (listEnd ka) -> leftFrom ka a l=residual ka a n l.
Proof. intro E. unfold leftFrom. f_equal. lia. Qed.
Lemma left_split ka a n l : a+n<=S (listEnd ka) -> leftFrom ka a l=residual ka a n (leftFrom ka (a+n) l).
Proof. intro E. unfold leftFrom. rewrite <-residual_app. f_equal. lia. Qed.
(* The cells that the last block leaves in front of the frozen word, and how it ends there: they return to the stack l that the pass has left. *)
Definition lastRow (ka : nat) : nat := Z.to_nat (3 * GK ka (listEnd ka) + 9 * Z.of_nat (P0K ka) + 29)%Z.
Lemma lastRow_val ka : (3 <= ka)%nat -> Z.of_nat (lastRow ka) = (3 * GK ka (listEnd ka) + 9 * Z.of_nat (P0K ka) + 29)%Z.
Proof. intro K. pose proof (GK_low ka K (listEnd ka)). unfold lastRow. lia. Qed.
Theorem last_return ka l g Z : 3 <= ka -> let P0 := P0K ka in
  ready (leftFrom ka (listEnd ka) l) ([S0]^^(2 * Z.to_nat (GK ka (listEnd ka)) + 9 * P0 + 25 + g) *> Z) -[tm]->+ ready l ([S0]^^(lastRow ka) *> frozen_word.fzB P0 ([S0]^^g *> Z)).
Proof.
  intros Hk P0. pose proof (GK_low ka Hk (listEnd ka)). pose proof (lastRow_val ka Hk). rewrite (left_end ka _ 1) by lia. replace (lastRow ka) with (3 * Z.to_nat (GK ka (listEnd ka)) + 9 * P0 + 29) by (unfold P0; lia).
  rewrite <- (frozen_block.wov_fzB P0 _ ltac:(unfold P0, P0K; lia)). exact (list_ends ka _ g Hk (proj2 (fits_iff ka _ Hk) (le_n _)) l Z).
Qed.
(* Every visit takes two blocks. *)
Lemma left_pair ka i l : 3<=ka -> fits ka (S i) -> leftFrom ka i l=residual ka i 2 (leftFrom ka (i+2) l).
Proof. intros K F. apply left_split. apply (fits_iff ka _ K) in F. lia. Qed.
Local Open Scope Z_scope.
Lemma FF_pK ka : child_behind_parent.FF (P0K ka) = 16 * (2 ^ pK ka * 2 ^ pK ka).
Proof. unfold child_behind_parent.FF. rewrite p4plus, Z.mul_comm. f_equal. rewrite p4_eq. change 4 with (2 * 2). rewrite Z.pow_mul_l. reflexivity. Qed.
