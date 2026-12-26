From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e111_item lin3e123_tg lin3e123_chk lin3e130_cy lin3e466_split lin3e38_lvl lin3e465_exit lin3e465_origin lin3e466_plan.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition merge_credit gf R total :=
 exists T z its, lower795 T /\ high_credit T z /\
 cap_train (PL 6 2) 10 T gf R /\ den T 0inf=itemsV its (den (runsB (PL 6 2) (Some gf) R) 0inf) /\
 Forall2 inItB its (map toIt marks6) /\ total=(z+Z.of_nat (ilen its))%Z.
