From BusyCoq Require Helper.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Lemma zeros_split c d (r : side) : [0]^^(c + d) *> r = [0]^^c *> [0]^^d *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
