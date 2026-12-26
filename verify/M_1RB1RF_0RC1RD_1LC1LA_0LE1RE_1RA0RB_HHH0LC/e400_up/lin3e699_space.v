From L3 Require lin3e221_loop lin3e259_block lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e374_dates lin3e445_root lin3e502_date lin3e548_count lin3e696_room lin3e699_bound lin3e699_guard lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e35_kap lin3e36_resK lin3e83_law lin3e221_loop lin3e259_block lin3e368_origin lin3e374_dates lin3e445_root lin3e502_date lin3e548_count lin3e696_room.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK P0K lin3e137_cnt.cntA lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e699_bound lin3e36_res.
Local Open Scope nat_scope.
Lemma indices q :
 pairsB false 2 q=18+4*q /\ indexB false 2 q=20+8*q /\ waitB false 2 q=3+2*q.
Proof. unfold pairsB,indexB,waitB,indexAt,waitingAt,pairsAt,origin. lia. Qed.
Local Transparent pK lastRoom.
Theorem exact_budget n q :
 let k:=level n in 7<=k -> first_date k<=q ->
 (root_budget n false 2 q <-> turnsOK k q=true).
Proof.
 intros k K L. unfold root_budget. fold k.
 destruct (indices (q+2)) as (_ & E & H).
 rewrite E,H,gates_exact by lia.
 rewrite (proj1 (indices q)),(proj1 (indices (q+1))).
 split;[tauto|]. intro T. pose proof (charge_late k _ T) as B.
 pose proof (stack_size n) as C. fold k in C.
 pose proof (psize k ltac:(lia)) as D. unfold pK in *.
 unfold fitsK,PbK,pairBase,firstIndex,origin,i0K.
 pose proof (Nat.Div0.mul_div_le k 2). split;[lia|split;[split;lia|exact T]].
Qed.
Lemma mature_room k :
 7<=k -> first_date k<=lastRoom k.
Proof.
 intro K. rewrite correct_date.
 pose proof (psize k ltac:(lia)) as D. unfold pK in D.
 unfold lin3e696_room.lastRoom.
 pose proof (Nat.div_mod (P0K k-(257+2*k)) 36 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (P0K k-(257+2*k)) 36 ltac:(lia)). lia.
Qed.
