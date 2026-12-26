From L3 Require lin3e699_guard lin3e699_pin lin3e787_stop lin3e83_law lin3w02_s16gen.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e83_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e699_pin lin3e787_stop.
Local Open Scope Z_scope.
Local Opaque Yq pK lin3e35_kap.P0K lastTurn Z.pow.
Theorem cross_three_turn k q :
 (7<=k)%nat -> 160*1021*lin3e699_pin.measured k (S q)<2^pK k -> 2^pK k<=5*256*1021*lin3e699_pin.measured k (S q) ->
 lastTurn k=S q /\ chooseStop k (S q)=CrossThree.
Proof.
 intros K A B. pose proof (lin3w02_s16gen.measured_pos k (S q)) as P.
 assert (S:chooseStop k (S q)=CrossThree).
 { unfold chooseStop. cbv zeta. rewrite (proj2 (Z.leb_gt _ _)) by lia. rewrite (proj2 (Z.leb_gt _ _)) by lia.
   rewrite (proj2 (Z.leb_gt _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
 split;[apply (lin3w02_s16gen.stop_turn k q K);rewrite S;discriminate|exact S].
Qed.
Theorem five_three k q : chooseStop k q=CrossThree -> 5*lin3e699_pin.measured k q<2^pK k.
Proof.
 pose proof (lin3w02_s16gen.measured_pos k q) as P. revert P. unfold chooseStop. cbv zeta.
 generalize (lin3e699_pin.measured k q) (2^pK k). intros y a P.
 destruct (Z.leb_spec a (5*y));[discriminate|]. intros _. assumption.
Qed.
