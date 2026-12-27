From L3 Require Import e25_to_e74_c0 e67_to_e72_word e74_to_e196_spill.
Import lin3e67_step lin3e70_step lin3e56_k4.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3e74_rec.
Import ListNotations.
Local Open Scope Z_scope.
Definition tA4 : Z := tAzE (setM lv4 0 0).
Definition LamC (Zc : N) : Z := tA4 - eAz 3 - Z.of_N Zc - 1.
Strategy expand [tA4].
Lemma tA4_eq : tAzE (setM lv4 0 0) = tA4.                               Proof. reflexivity. Qed.
Global Opaque tA4.
