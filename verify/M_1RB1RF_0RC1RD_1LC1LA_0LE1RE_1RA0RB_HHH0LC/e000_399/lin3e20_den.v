From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d25_train.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Fixpoint trainRunsN (hs : list N) (Rr : list run) : list run :=
  match hs with [] => Rr | h :: hs' => (S1, 6%N) :: (S0, h) :: trainRunsN hs' Rr end.
Lemma trainRunsN_den hs Rr : den (trainRunsN hs Rr) 0inf = trainR (map N.to_nat hs) (den Rr 0inf).
Proof. induction hs as [|h hs IH]; [reflexivity|]. cbn [trainRunsN den map trainR]. rewrite IH. reflexivity. Qed.
