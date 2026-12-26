From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e244_move lin3e244_loop lin3e245_window lin3e245_last lin3e245_test.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma two_price3 ka k r s u st : 3<=ka -> lifts3 ka k -> waiting st ->
 let st1:=advance3 ka r st in let st2:=advance3 ka s st1 in
 let b:=frontLast ka r st in let c:=frontLast ka s st1 in let d:=frontLast ka u st2 in
 bounded3 ka b -> bounded3 ka c -> bounded3 ka d -> (b<=d)%Z ->
 passes3 ka k u st2.
Proof.
 destruct st as [[[rs G] [g|]] [a|]]; intros K W T;try contradiction.
 intros st1 st2 b c d B C D L.
 exact (test3 ka k b c d _ K W B C D L
    (priced3 _ _ _ K (proj1 (proj2 B)) (proj1 (proj2 C)))).
Qed.
