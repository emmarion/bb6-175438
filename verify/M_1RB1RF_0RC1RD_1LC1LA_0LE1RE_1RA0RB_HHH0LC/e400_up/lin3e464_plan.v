From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e123_chk lin3e223_place lin3e462_plan lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition border_row P H j :=
 JOc (OAb (repeat (GBm 3 (2*Z.of_nat P+3) (2*Z.of_nat P+5)) j ++
    [DBt 1 (N.of_nat P); DBt 0 1]) 3 (2*Z.of_nat H+4) (2*Z.of_nat H+5)).
Definition border6 := border_row (upperP 6) (Pnx (upperP 6)) 17.
Definition after_border : cst := (KV,1,3,33570348%N,999992624%Z).
Lemma test_border : cchk after_rows [border6]=Some after_border.
Proof. vm_compute. reflexivity. Qed.
