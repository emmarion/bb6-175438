From L3 Require lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e502_date lin3e548_count lin3e699_bound lin3e699_guard lin3e699_space lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e35_kap lin3e36_resK lin3e83_law lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e368_origin lin3e502_date lin3e548_count.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK P0K cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e36_res lin3e699_bound lin3e699_space.
Local Open Scope nat_scope.
Local Transparent pK.
Definition partialSpace n q :=
 let k:=level n in let h:=18+4*q in
 first_date k<=q /\ 2*fourMore h<=cntA (S n) false /\
 fitsK k (pairBase k false h+10).
Theorem room_to_cross n :
 let k:=level n in 7<=k -> partialSpace n (lastTurn k).
Proof.
 intros k K. destruct (turn_spec k K) as (H & _ & B).
 pose proof (charge_late k _ (B (lastTurn k-1) ltac:(lia))) as L.
 pose proof (stack_size n) as C. fold k in C.
 pose proof (psize k ltac:(lia)) as D. unfold pK in *.
 unfold partialSpace. fold k.
 pose proof (mature_room k K). split;[lia|].
 unfold fourMore,fitsK,PbK,pairBase,firstIndex,origin,i0K.
 pose proof (Nat.Div0.mul_div_le k 2). split;[lia|split;lia].
Qed.
