From L3 Require lin3e257_measured lin3e259_trail lin3e38_k2 lin3e502_date lin3e504_age lin3e504_hist lin3e9_inv.
From Coq Require Import Arith NArith ZArith Znumtheory Lia List.
From L3 Require Import lin3e9_inv lin3e38_k2 lin3e502_date.
Import ListNotations.
From L3 Require Import lin3e504_age lin3e259_trail lin3e257_measured lin3e504_hist.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition writes ka Q m := map (trailAt (lowD ka 3) (due ka Q)) (seq 0 m).
Definition standard ka x := (x mod mZ (ka+5)=c2K ka)%Z.
Theorem marker_class ka Q j :
 6<=ka -> j<Q ->
 (standard ka (trailAt (lowD ka 3) (due ka Q) j) <-> first_date ka+S j<=Q).
Proof.
 intros K J. unfold standard. rewrite written_value by assumption.
 unfold old. rewrite aged_class by lia. unfold due. rewrite class_date by exact K. lia.
Qed.
Local Opaque c2K lin3e227_relay.balanceAt.
