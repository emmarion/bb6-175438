From L3 Require lin3e137_cnt lin3e221_loop lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e502_date lin3e525_relay lin3e548_count lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e702_case lin3e83_law lin3e92_inv.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e83_law lin3e137_cnt lin3e221_loop lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e502_date lin3e525_relay lin3e548_count.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e699_bound lin3e699_space lin3e699_pin lin3e702_case lin3e36_res.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition tailBase k q := pairBase k false (18+4*q)+10.
Definition tailWait q := S (S (3+2*(q+2))).
Definition tailPairs q := 18+4*S q.
Local Transparent pK.
Theorem fourth_room n q :
 let k:=level n in let h:=tailPairs q in let a:=tailBase k q in
 7<=k -> lowerBand k q ->
 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA (S n) false /\
 i0K k+(a-2)=20+8*(q+2)+6.
Proof.
 intros k h a K H.
 pose proof (fourth_date k q K (lower_multiplier _ _ H)) as E.
 destruct (turn_spec k K) as (L & _ & B).
 pose proof (charge_late k _ (B (q-1) ltac:(lia))) as U.
 pose proof (stack_size n) as A. fold k in A.
 pose proof (mature_room k K) as T. rewrite correct_date in T.
 pose proof (psize k ltac:(lia)) as P.
 unfold h,a,tailPairs,tailBase,pairBase,firstIndex,origin,i0K.
 pose proof (Nat.Div0.mul_div_le k 2). unfold pK in *. repeat split;lia.
Qed.
Theorem fourth_amount k q :
 let i:=20+8*(q+2)+6 in let t:=tailWait q in
 7<=k -> lowerBand k q -> expOK i (2+t) /\ (2^pK k<=160*Yq k i (2+t))%Z.
Proof.
 intros i t K H.
 pose proof (fourth_date k q K (lower_multiplier _ _ H)) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (b:=(20+8*(q+2))%nat). set (u:=(3+2*(q+2))%nat).
 assert (A:largeExp k b u) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 pose proof (V (b+6)%nat (S (S u)) ltac:(lia)) as G.
 destruct (four_amounts k b u ltac:(lia) A) as (_ & _ & D & _).
 split;[exact (valOKh_exp k ltac:(lia) _ _ G)|].
 change (2^pK k <= 160*amount k (b+6) (S (S u)))%Z.
 rewrite D. assert (U:amount k b u=measured k q) by apply meter_formula.
 rewrite U. unfold lowerBand in H. cbv zeta in H. lia.
Qed.
