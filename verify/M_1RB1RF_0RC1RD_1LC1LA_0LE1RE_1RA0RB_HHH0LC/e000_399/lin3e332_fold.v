From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma compare_new (a b c d:Z) : a<=b -> b+3*c+9*16411559+5<=d -> a+3*c+9*16411559+5<=d.
Proof. lia. Qed.
