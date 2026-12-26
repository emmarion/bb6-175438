From L3 Require lin3e224_class lin3e308_test lin3e525_relay lin3e699_bound lin3e699_pin lin3e699_space lin3e702_case lin3e92_inv.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e224_class lin3e308_test lin3e525_relay.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e83_law.Yq lin3e83_law.pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
Local Open Scope Z_scope.
Local Opaque lin3e699_guard.lastTurn.
From L3 Require Import lin3e92_inv lin3e699_bound lin3e699_space lin3e699_pin lin3e702_case.
Local Open Scope Z_scope.
Theorem lower_valid k q :
 (7<=k)%nat -> lowerBand k q ->
 valOKh k (20+8*(q+2)+6) (2+S (S (3+2*(q+2)))).
Proof.
 intros K H.
 pose proof (fourth_date k q K (lower_multiplier _ _ H)) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 pose proof (V (i+6)%nat (S (S t)) ltac:(lia)) as G.
 exact G.
Qed.
