From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e123_chk lin3e459_msg lin3e223_place lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition band_row P j :=
 JOc (OAb (repeat (GBm 3 (2*Z.of_nat P+3) (2*Z.of_nat P+5)) j ++
    [DBt 1 (N.of_nat P); DBt 0 1]) 3 (2*Z.of_nat P+3) (2*Z.of_nat P+4)).
Definition rows6 := band_row (upperP 6) 10 :: repeat (band_row (upperP 6) 18) 22.
Definition after_rows : cst := (KV,1,3,33319120%N,999992666%Z).
Lemma plan_rows : cchk after_word rows6=Some after_rows.
Proof. vm_compute. reflexivity. Qed.
