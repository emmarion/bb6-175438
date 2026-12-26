From L3 Require lin3e257_measured lin3e259_trail lin3e504_age lin3e504_class lin3h15_base lin3h15_e504_hist.
From Coq Require Import Arith NArith ZArith Znumtheory Lia List.
Import ListNotations.
From L3 Require Import lin3e504_age lin3e259_trail lin3e257_measured lin3e504_class lin3h15_base lin3h15_e504_hist.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Line.
Context {LINE_ : Line}.
Local Notation class_date := (@lin3h15_base.class_date LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Definition writes ka Q m := map (trailAt (lowD ka 3) (due ka Q)) (seq 0 m).
Theorem marker_class ka Q j :
 6<=ka -> j<Q ->
 (standard ka (trailAt (lowD ka 3) (due ka Q) j) <-> first_date ka+S j<=Q).
Proof.
 intros K J. unfold standard. rewrite written_value by assumption.
 unfold old. rewrite aged_class by lia. unfold due. rewrite class_date by exact K. lia.
Qed.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt.
End Line.
