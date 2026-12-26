From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia ZArith NArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma lpow_len (n : nat) : length ([S0]^^n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
