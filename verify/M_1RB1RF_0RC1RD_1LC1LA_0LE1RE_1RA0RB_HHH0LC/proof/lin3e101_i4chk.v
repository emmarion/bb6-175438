From L3 Require Import e56_to_e84_odd e63_to_e72_lev e70_to_e84_gen.
Import lin3e67_step lin3e70_step lin3e56_k4.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition tA4 : Z := tAzE lv4.
Definition LamC (Zc : N) : Z := tA4 - eAz 3 - Z.of_N Zc - 1.
Strategy expand [tA4].
Lemma tA4_eq : tAzE lv4 = tA4. Proof. reflexivity. Qed.
Global Opaque tA4.
