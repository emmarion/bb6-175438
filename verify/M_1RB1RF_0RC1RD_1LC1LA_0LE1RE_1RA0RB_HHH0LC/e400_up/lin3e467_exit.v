From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e111_item lin3e123_tg lin3e123_chk lin3e130_cy lin3e38_lvl lin3e344_word lin3e466_exit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition word_credit R total :=
 exists gf z its, merge_credit gf R z /\ frozen_high (PL 6 2) gf /\
 den (runsB (PL 6 2) (Some gf) R) 0inf=itemsV its (den R 0inf) /\
 Forall2 inItB its (map toIt [high_word (PL 6 2)]) /\ total=(z+Z.of_nat (ilen its))%Z.
