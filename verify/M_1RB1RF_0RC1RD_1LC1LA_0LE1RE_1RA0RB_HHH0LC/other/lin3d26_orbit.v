From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d26_walk.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma startsPO'_fw K W : Forall (le 2) K -> lin3w_wipe.startsPO' W = true -> lin3w_wipe.startsPO' (fw K W) = true.
Proof.
  revert W. induction K as [|t K IH]; intros W HK HW; [exact HW|].
  inversion HK; subst. rewrite fw_cons. apply IH; [assumption|]. apply lin3w_wipe.startsPO'_wstep. assumption.
Qed.
