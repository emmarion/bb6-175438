From L3 Require lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e449_law lin3e450_amount lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e787_stop lin3e83_law lin3e92_inv.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e525_relay.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e449_law lin3e699_bound lin3e699_space lin3e699_pin lin3e450_amount lin3e787_stop.
Local Open Scope Z_scope.
Definition wideFour k q :=
 let x:=1021*256*1021*measured k q in 28*x<2^pK k<=160*x.
Lemma wide_multiplier k q : wideFour k q -> fourthBand k q.
Proof. unfold wideFour,fourthBand. cbv zeta. lia. Qed.
Lemma wide_date k q : (7<=k)%nat -> wideFour k q -> lastTurn k=q.
Proof. intros K H. exact (fourth_date k q K (wide_multiplier _ _ H)). Qed.
Lemma wide_stop k q : wideFour k q -> chooseStop k q=MergeFour.
Proof.
 unfold wideFour,chooseStop. cbv zeta. intros [A B].
 assert (0<measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 reflexivity.
Qed.
Theorem wide_valid k q :
 (7<=k)%nat -> wideFour k q ->
 valOKh k (20+8*(q+2)+6) (2+S (S (3+2*(q+2)))).
Proof.
 intros K H.
 pose proof (fourth_date k q K (wide_multiplier _ _ H)) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 exact (V (i+6)%nat (S (S t)) ltac:(lia)).
Qed.
Theorem wide_deficit k q :
 (7<=k)%nat -> wideFour k q ->
 wide_band k (20+8*(q+2)+6) (2+S (S (3+2*(q+2)))).
Proof.
 intros K H.
 pose proof (fourth_date k q K (wide_multiplier _ _ H)) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 pose proof (V (i+6)%nat (S (S t)) ltac:(lia)) as G.
 destruct (four_amounts k i t ltac:(lia) A) as (_ & _ & D & _).
 apply (wide_Y k (i+6) (2+S (S t)) ltac:(lia) ltac:(lia) (valOKh_exp k ltac:(lia) _ _ G)).
 fold (amount k (i+6) (S (S t))). rewrite D.
 assert (U:amount k i t=measured k q) by apply meter_formula.
 rewrite U. unfold wideFour in H. cbv zeta in H. lia.
Qed.
