From L3 Require Import lin3e67_step lin3e70_step lin3e56_k4.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e74_rec.
Local Open Scope Z_scope.
Definition tA4 : Z := tAzE (setM lv4 0 0).
Definition LamC (Zc : N) : Z := tA4 - eAz 3 - Z.of_N Zc - 1.
Strategy expand [tA4].
Lemma tA4_eq : tAzE (setM lv4 0 0) = tA4.                               Proof. reflexivity. Qed.
Global Opaque tA4.
