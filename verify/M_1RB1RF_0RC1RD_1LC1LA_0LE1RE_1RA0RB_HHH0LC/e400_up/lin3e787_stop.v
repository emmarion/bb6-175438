From L3 Require lin3e134_tok lin3e221_blocks lin3e221_full lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e83_law lin3e92_inv.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e525_relay.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e699_bound lin3e699_space lin3e308_factor lin3e134_tok lin3e221_full lin3e221_blocks lin3e92_inv lin3e699_pin.
Local Open Scope Z_scope.
Local Opaque measured.
Inductive stopKind := CrossOne | CrossTwo | MergeTwo | CrossThree | CrossFour | MergeFour.
Definition chooseStop k q :=
 let y:=measured k q in let a:=2^pK k in
 if a<=?5*y then CrossOne else
 if a<=?5*1021*y then CrossTwo else
 if a<=?160*1021*y then MergeTwo else
 if a<=?5*256*1021*y then CrossThree else
 if a<=?5*1021*256*1021*y then CrossFour else MergeFour.
Definition stopSpec k i t mode :=
 let one:=enables k i t in
 let two:=enables k (i+2) (S t) in
 let pay:=mergeOK k (i+2) (S t) in
 let three:=enables k (i+4) (S t) in
 let four:=enables k (i+6) (S (S t)) in
 match mode with
 | CrossOne=> ~one
 | CrossTwo=> one /\ ~two
 | MergeTwo=> one /\ two /\ ~pay
 | CrossThree=> one /\ pay /\ ~three
 | CrossFour=> one /\ pay /\ three /\ ~four
 | MergeFour=> fourthFailure k i t
 end.
Lemma crossing_amount k i t : (3<=k)%nat -> valOKh k i (2+t) ->
 (enables k i t <-> 5*amount k i t<2^pK k).
Proof.
 intros K V. unfold enables.
 rewrite (cross_Y k K i (2+t) ltac:(lia) (valOKh_exp k K _ _ V)).
 fold (amount k i t). pose proof (valOKh_valOK k K _ _ V). tauto.
Qed.
Theorem stop_exact k q :
 (7<=k)%nat -> lastTurn k=q ->
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) (chooseStop k q).
Proof.
 intros K <-. set (q:=lastTurn k).
 destruct (turn_spec k K) as (L & Bad & _). fold q in L,Bad.
 pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (B & C & D & _).
 assert (U:amount k i t=measured k q) by (apply meter_formula).
 assert (Bound:2^pK k<=160*1021*256*1021*measured k q).
 { unfold turnsOK in Bad. apply Z.ltb_ge in Bad. exact Bad. }
 unfold stopSpec,fourthFailure,chooseStop. cbv zeta.
 destruct (Z.leb_spec (2^pK k) (5*measured k q));[rewrite crossing_amount by (try lia;apply V;lia);lia|].
 destruct (Z.leb_spec (2^pK k) (5*1021*measured k q));[rewrite !crossing_amount by (try lia;apply V;lia);lia|].
 destruct (Z.leb_spec (2^pK k) (160*1021*measured k q)).
 { rewrite !crossing_amount,merge_amount by (try lia;apply V;lia). lia. }
 destruct (Z.leb_spec (2^pK k) (5*256*1021*measured k q)).
 { rewrite !crossing_amount,merge_amount by (try lia;apply V;lia). lia. }
 destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*measured k q)).
 - rewrite !crossing_amount,merge_amount by (try lia;apply V;lia). lia.
 - unfold fourthFailure. rewrite !crossing_amount,!merge_amount by (try lia;apply V;lia). lia.
Qed.
