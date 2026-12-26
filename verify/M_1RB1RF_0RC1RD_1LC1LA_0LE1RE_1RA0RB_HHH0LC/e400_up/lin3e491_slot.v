From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e92_crossz lin3e228_loop lin3e224_class lin3e224_margin lin3e221_next.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bounds20 ka : 6<=ka -> (window ka 20 3 5 <-> ka<=19).
Proof.
 intro K. unfold window,largeExp,margin,smallIndex.
 pose proof (pK_big ka ltac:(lia)). lia.
Qed.
