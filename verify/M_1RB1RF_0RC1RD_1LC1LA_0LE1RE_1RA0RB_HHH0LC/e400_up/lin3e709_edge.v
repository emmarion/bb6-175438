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
Local Transparent pK Yq.
Theorem four_short k i t :
 3<=k -> 5<=t -> expOK i (2+t) ->
 (8*Yq k i (2+t)<2^pK k<=10*Yq k i (2+t))%Z ->
 (capK k<=tokJ k (i+2) (t-2) /\ tokJ k (i+2) (t-1)<=14)%Z.
Proof.
 intros K T E W.
 assert (Y:forall j,2<=j<=2+t -> (0<=expZ i j)%Z)
   by (intros;unfold expZ,expOK in *;lia).
 assert (R:forall j,2<=j<2+t -> (256*Yq k i (j+1)=1021*Yq k i j)%Z).
 { intros j J. rewrite Nat.add_1_r. apply Yq_j1;[exact K|lia|apply Y;lia]. }
 pose proof (R (t-2) ltac:(lia)) as A. pose proof (R (t-1) ltac:(lia)) as B.
 pose proof (R t ltac:(lia)) as C. pose proof (R (t+1) ltac:(lia)) as D.
 replace (t-2+1) with (t-1) in A by lia. replace (t-1+1) with t in B by lia.
 replace (t+1+1) with (2+t) in D by lia.
 split.
 - apply (proj2 (cross_Y k K (i+2) (t-2) ltac:(lia) ltac:(unfold expZ,expOK in *;lia))).
   rewrite (Yq_i2 k K i _ (Y (t-2) ltac:(lia))). lia.
 - apply (proj2 (full_Y k K (i+2) (t-1) ltac:(lia) ltac:(unfold expZ,expOK in *;lia))).
   rewrite (Yq_i2 k K i _ (Y (t-1) ltac:(lia))). lia.
Qed.
Theorem first_charge k q :
 let i:=20+8*(q+2)+6 in let t:=tailWait q in
 7<=k -> lowerBand k q -> (8*Yq k i (2+t)<2^pK k<=10*Yq k i (2+t))%Z.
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
 change (8*amount k (b+6) (S (S u))<2^pK k<=10*amount k (b+6) (S (S u)))%Z.
 rewrite D. assert (U:amount k b u=measured k q) by apply meter_formula.
 rewrite U. exact H.
Qed.
