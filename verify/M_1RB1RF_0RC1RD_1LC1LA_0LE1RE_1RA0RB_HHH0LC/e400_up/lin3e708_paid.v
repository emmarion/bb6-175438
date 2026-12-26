From L3 Require lin3e134_tok lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e702_case lin3e705_gate lin3e83_law lin3e92_crossz lin3e92_inv.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e525_relay.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e699_bound lin3e699_space lin3e699_pin lin3e702_case lin3e705_gate lin3e92_crossz lin3e134_tok.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem fourth_paid k q :
 let i:=20+8*(q+2)+6 in let t:=tailWait q in
 7<=k -> lowerBand k q -> (capK k<=tokJ k i (t+1))%Z.
Proof.
 intros i t K H.
 pose proof (fourth_date k q K (lower_multiplier _ _ H)) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (b:=(20+8*(q+2))%nat). set (u:=(3+2*(q+2))%nat).
 assert (A:largeExp k b u) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 pose proof (V (b+6)%nat (S (S u)) ltac:(lia)) as G.
 destruct (four_amounts k b u ltac:(lia) A) as (_ & _ & D & _).
 pose proof (proj1 (fourth_amount k q K H)) as J. fold i t in J.
 assert (T:1<=t) by (unfold t,tailWait;lia).
 apply (proj2 (cross_Y k ltac:(lia) i (t+1) ltac:(lia) ltac:(unfold expZ,expOK in *;lia))).
 pose proof (Yq_j1 k ltac:(lia) i (t+1) ltac:(lia) ltac:(unfold expZ,expOK in *;lia)) as R.
 replace (S (t+1)) with (2+t) in R by lia.
 change (256*amount k (b+6) (S (S u))=1021*Yq k i (t+1))%Z in R.
 rewrite D in R. assert (U:amount k b u=measured k q) by apply meter_formula.
 rewrite U in R. unfold lowerBand in H. cbv zeta in H. lia.
Qed.
