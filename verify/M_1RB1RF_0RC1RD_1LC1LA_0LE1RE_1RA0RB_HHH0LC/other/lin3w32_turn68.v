From L3 Require lin3e699_guard lin3e699_pin lin3e787_stop lin3e83_law lin3f01_guard lin3w02_s16gen lin3w15_turn.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e83_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e699_pin lin3e787_stop lin3f01_guard.
Local Open Scope Z_scope.
Local Opaque Yq pK lin3e35_kap.P0K lastTurn Z.pow.
Theorem cross_three_full k q : (7<=k)%nat -> 160*1021*lin3e699_pin.measured k (S q)<2^pK k -> 4*2^pK k<=15*256*1021*lin3e699_pin.measured k (S q) ->
 lastTurn k=S q /\ chooseStop k (S q)=CrossThree /\ tailArith k (S q) CrossThree.
Proof.
 intros K A B. pose proof (lin3w02_s16gen.measured_pos k (S q)) as P.
 destruct (lin3w15_turn.cross_three_turn k q K A ltac:(lia)) as [T S]. split;[exact T|]. split;[exact S|]. unfold tailArith. cbv zeta. right. exact B.
Qed.
