(* The linear costs of a reading are small against the range of a register. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require margin_range.
From L3 Require Import frozen_word.
Import frozen_word register_state margin_range.
Local Open Scope nat_scope.
Lemma BQ_ge q : (64 * Z.of_nat q + 400 <= BQ q)%Z.
Proof. unfold BQ. lia. Qed.
Lemma BQ_lin q : BQ q=(104*Z.of_nat q+456)%Z.
Proof. unfold BQ. lia. Qed.
Lemma BQ_small q : 21 <= q -> (1073741824 * BQ q <= 2 * p4 q)%Z.
Proof.
  induction 1 as [|q Hq IH]; [vm_compute; discriminate|].
  rewrite register_size.fourS. unfold BQ in *. lia.
Qed.
Definition fzOK (p : nat) : Prop := fzcl p = 7 * p + 11.
