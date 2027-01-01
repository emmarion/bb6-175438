(* The largest price AP of a fresh register that still merges, and the cost KR of one row: both from the cells of the fresh word. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require register_jump register_round word_block word_cell_count word_bounds register_climb register_cost.
Import ListNotations.
Import register_jump register_round word_block word_cell_count.

Local Open Scope N_scope.
Lemma tlen_tailOf x : (phi_ x + tlen (tailOf (plo x)))%nat = (N.to_nat (ccl x) + 2)%nat.
Proof. destruct x; reflexivity. Qed.
Lemma vbody_cells H w : w <> [] ->
  N.of_nat (rl (enc (vbody H w)) + tlen (vtail w)) =
  4 + N.of_nat (dsum H) + 3 * N.of_nat (length H) + 6 * N.of_nat (length w) + cellsW w.
Proof.
  intro Hw. destruct (exists_last Hw) as [u [x Ex]]. subst w.
  unfold vbody, vtail. rewrite removelast_last, last_last, rl_enc.
  cbn [dsum length]. rewrite !word_cell_count.dsum_app, !length_app, word_cell_count.dg_len'. cbn [dsum length].
  rewrite cellsW_app. cbn [cellsW length].
  pose proof (dsum_dg u) as E. pose proof (tlen_tailOf x) as E2.
  lia.
Qed.
Definition hdd (hb : bool) : nat := if hb then 0%nat else 1%nat.
(* The highest amount at which a fresh register still lands, less 1, and the token of a contact at the amount 0, less 6. *)
Definition AP (P : nat) : Z := (6 * Z.of_N (LpN P) - 8 - 2 * Z.of_nat P - Z.of_N (kapG 3 P))%Z.
Definition KR (P : nat) : Z := (3 * AP P + 6 * Z.of_N (LpN P) + 26)%Z.
(* The toll of a size: what a register pays to fall through all its levels. Its first fall takes 6 L of it, and the levels below take 2 L. *)
Definition tollL (P : nat) : Z := (AP P + 2 * Z.of_N (LpN P) + 6)%Z.
(* What a fall with the price x leaves of the gap H in which it ends. *)
Definition leanGap P x H := Z.to_N (Z.of_N H-4*(tollL P-x)-12)%Z.
Lemma toll_nonneg P : (0 <= tollL P)%Z.
Proof.
  unfold tollL, AP, kapG. pose proof (word_bounds.cellsW_le (blkN P (LpN P - 3))) as C. rewrite blkN_length in C.
  pose proof (register_climb.Lp_ge P). rewrite LpN_eq in *. lia.
Qed.
Lemma LpN_ge5 P : (1 <= P)%nat -> 5 <= LpN P.
Proof. destruct P as [|P]; [lia|]. intros _. rewrite LpN_S. pose proof (LpN_pos P). lia. Qed.
