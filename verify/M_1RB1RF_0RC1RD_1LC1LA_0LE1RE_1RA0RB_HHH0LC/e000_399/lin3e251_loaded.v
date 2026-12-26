From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e8_arith lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e244_loop lin3e245_window lin3e245_last lin3e245_test lin3e245_fund lin3e251_guard lin3e38_up lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition start3 ka r u rs y := advance3 ka (shift3 ka u r) (freshL rs y).
Definition fill3 ka r u rs y := twoZones ka r (S u) (start3 ka r u rs y).
Lemma start3_length ka r u rs y :
 length (rsOf (start3 ka r u rs y))=S (length rs).
Proof.
 unfold start3,freshL,advance3. cbn [rsOf fst]. unfold newLv.
 rewrite trR_length,map_length. reflexivity.
Qed.
Lemma fill3_guards n rs r h u y k :
 let ka:=level n in let d:=shift3 ka u r in let st:=freshL rs y in
 let z:=fill3 ka r u rs y in let d':=shift3 ka (3+u) r in
 5+length rs+u<=h -> series3 ka r h -> lifts3 ka k ->
 (p4 (odd4 n)<=Z.of_nat y)%Z -> aligned3 ka d st ->
 passes3 ka k d' z /\ funded3 ka y z.
Proof.
 intros ka d st z d' L F W Y U.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (series_cap ka r h u rs F ltac:(lia)) as C.
 pose proof (proj1 (proj2 (proj1 (front_last ka d st K U C)))) as A.
 pose proof (proj1 (next_zone ka r h u st K F ltac:(lia)
   ltac:(change (length rs+u<=h);lia) U I)) as M.
 set (xs:=newLv (KR (front3 ka)) d rs).
 assert (Len:length xs=S (length rs)) by (unfold xs,newLv;rewrite trR_length,map_length;reflexivity).
 exact (loaded_guards n xs r h (S u) (frontLast ka d st) y k ltac:(lia) F W A Y M).
Qed.
