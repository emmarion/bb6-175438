(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_e30_gen.
Unset Lia Cache. Unset Nia Cache.

Module lin3e32_scal.
Import lin3e26_step.
Local Open Scope Z_scope.
Lemma reOf_val cr rl : reOf cr rl = 1021 * rl + 4 * cr.
Proof. reflexivity. Qed.
End lin3e32_scal.

Module lin3e33_lean.
Import lin3e26_step.
Section Cyc.
Variable (cr:Z).
Local Open Scope Z_scope.
Definition T4 (r : Z) : Z := 256 * reOf cr (256 * reOf cr r + cr) + cr.
End Cyc.
End lin3e33_lean.

Module lin3e34_link.
Import lin3e26_step lin3e33_lean.
Local Open Scope Z_scope.
Section Link.
Variable cr : Z.
Definition rbF (u : Z) : Z := reOf cr (reOf cr u).
Definition rcF (u : Z) : Z := reOf cr (256 * reOf cr u + cr).
Definition rdF (u : Z) : Z := reOf cr (rcF u).
Definition tauF : Z := T4 cr 0.
End Link.
End lin3e34_link.
