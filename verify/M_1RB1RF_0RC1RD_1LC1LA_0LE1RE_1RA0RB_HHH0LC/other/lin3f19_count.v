From L3 Require lin3e137_cnt lin3e221_loop lin3e548_count lin3e699_bound lin3e699_guard lin3e699_space lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e83_law lin3e137_cnt lin3e221_loop lin3e548_count.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e699_bound lin3e699_space.
Local Open Scope nat_scope.
Local Transparent pK.
Theorem last_count n :
 let k:=level n in 7<=k -> 2*(21+4*lastTurn k)+45<=cntA (S n) false.
Proof.
 intros k K. destruct (turn_spec k K) as (H & _ & B).
 pose proof (charge_late k _ (B (lastTurn k-1) ltac:(lia))) as L.
 pose proof (stack_size n) as C. fold k in C.
 pose proof (psize k ltac:(lia)) as D. unfold pK in *.
 pose proof (mature_room k K). lia.
Qed.
Corollary rows_count n :
 let k:=level n in 7<=k -> 2*(18+4*lastTurn k)+12<=cntA (S n) false.
Proof. intros k K. pose proof (last_count n K). fold k in H. lia. Qed.
