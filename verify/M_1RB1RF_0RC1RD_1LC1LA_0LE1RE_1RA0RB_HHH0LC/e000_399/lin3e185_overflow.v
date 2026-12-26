From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition oddEnd p := (1%nat::0%nat::dg (blkFast p (lin3e0_fastphi.LpF p-1)) ++ [0%nat],t1).
Lemma oddEnd_eq p : oddEnd p = endF (FO p t1).
Proof.
  unfold oddEnd. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq.
  replace (LpN p-1) with (N.of_nat (Lp p-1)) by (rewrite LpN_eq;lia).
  rewrite blkN_eq. reflexivity.
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
