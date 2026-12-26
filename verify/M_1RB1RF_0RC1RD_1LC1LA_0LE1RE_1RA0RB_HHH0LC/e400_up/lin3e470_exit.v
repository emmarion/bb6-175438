From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e111_item lin3e123_tg lin3e123_chk lin3e130_cy lin3e469_exit lin3e470_plan lin3e470_length lin3e51_wakef.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition terminal_credit r total :=
 exists rest z its, last_credit rest z /\
 den rest 0inf=itemsV its (fzB terminal6 0inf) /\
 Forall2 inItB its (map toIt [loose6 (Z.of_nat r)]) /\ total=(z+Z.of_nat (ilen its))%Z.
