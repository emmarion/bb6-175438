From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e36_resK lin3e484_both lin3e221_blocks lin3e494_front.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stripe_blocks ka i t nn : 3<=ka -> i0K ka<=i ->
 fitsK ka nn -> i-i0K ka+2<=nn -> stripe ka i t=blocks ka i t.
Proof.
 intros K I F J. pose proof (aligned_amount ka (i-i0K ka) nn K F J) as X.
 replace (i0K ka+(i-i0K ka)) with i in X by lia.
 unfold stripe,blocks,values,each. rewrite X. cbn [List.map]. rewrite map_map. reflexivity.
Qed.
