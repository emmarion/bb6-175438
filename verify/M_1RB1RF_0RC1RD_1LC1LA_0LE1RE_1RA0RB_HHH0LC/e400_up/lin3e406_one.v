From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e329_single lin3e406_entry lin3e406_eval.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma combine_offsets x y z : x mod 4=2 -> y mod 4=3 -> z mod 4=2 ->
 (x+y+2-z) mod 4=1.
Proof. lia. Qed.
Theorem offset_one : offset6=1.
Proof. exact (combine_offsets _ _ _ min_mod (start_mod actualFb) thr_mod). Qed.
