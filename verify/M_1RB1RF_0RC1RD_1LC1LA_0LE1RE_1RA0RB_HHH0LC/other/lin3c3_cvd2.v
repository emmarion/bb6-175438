From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Lemma LpF_S p : lin3e0_fastphi.LpF (S p) = (4 * lin3e0_fastphi.LpF p + 1)%N.
Proof. rewrite !lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma LpF_pos p : (1 <= lin3e0_fastphi.LpF p)%N.
Proof. unfold lin3e0_fastphi.LpF. lia. Qed.
