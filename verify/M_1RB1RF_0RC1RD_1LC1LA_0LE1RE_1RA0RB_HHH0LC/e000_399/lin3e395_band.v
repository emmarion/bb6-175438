From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e82_word lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e130_ind lin3e56_memo lin3e72_ind lin3e395_join lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition initial_width m fb :=
 wakeCost m fb + 6 * Z.of_nat (S (4*lp (seqL m)+11)) + 9.
Lemma measured_width m fb X n h :
  length X=S (4*lp (seqL m)+11) -> 0<=h ->
  Z.of_N n + Z.of_N (cellsW X) + h = wakeCost m fb ->
  Z.of_nat (N.to_nat n+clS (sEA m fb) X+N.to_nat (Z.to_N h))=initial_width m fb.
Proof.
 intros A B E. unfold clS,sEA. cbv zeta. rewrite cl_P by (discriminate || reflexivity).
 change (hc []) with 0%nat. change (tlen (kT K1)) with 1%nat.
 unfold initial_width. rewrite A. lia.
Qed.
