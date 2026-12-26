From Coq Require Import Arith ZArith Lia List.
From L3 Require Import lin3e20_zone lin3e512_turn lin3h15_base lin3h15_e525_root lin3h15_e525_plan lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four.
Import ListNotations.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Lemma top_four ka d G z :
 call ka (2*d+3) (lastRow ka d G) [] z ->
 calls ka (2*d) 4 (startRow d G) [] (startRow (S (S d)) (refund ka d)) z.
Proof.
 intro C. destruct (three_calls ka d G []) as (a & V & b & X & y & Y & E & ->).
 exists a. split;[exact V|]. exists b. split;[exact X|]. exists (@nil lev). split;[exact Y|].
 cbn [calls]. rewrite E. replace (S (S (S (2*d)))) with (2*d+3) by lia.
 exists z. split;[exact C|]. rewrite restart_fields. auto.
Qed.
End Line.
