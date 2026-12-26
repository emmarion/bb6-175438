From L3 Require lin3e0_fastphi lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition usedEndF4 (q : nat) (T : tailT) : nat :=
  cdiff (enc (phiOF q 0)) T
        (enc (1 :: 0 :: dg (lin3e1b_fastphi2.blkW2 q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Lemma usedEndF4_eq q T : usedEndF4 q T = usedEndF q T.
Proof. unfold usedEndF4, usedEndF. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
