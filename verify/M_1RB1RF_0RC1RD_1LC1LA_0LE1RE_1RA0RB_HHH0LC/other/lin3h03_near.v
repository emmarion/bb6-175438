From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3w_wipe lin3e137_cnt lin3e205_turn lin3e360_open.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma seven_pair m Fb s r : lin3w_wipe.CHr (from_index m Fb 7) [2;s] [Tp] r =
 input (S m+2) 7 s (from_index m Fb 9) r.
Proof.
 rewrite take_pair by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
 reflexivity.
Qed.
