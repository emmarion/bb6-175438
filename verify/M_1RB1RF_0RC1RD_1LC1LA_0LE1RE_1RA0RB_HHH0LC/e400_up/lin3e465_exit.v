From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e83_law lin3e111_item lin3e123_tg lin3e123_chk lin3e457_open lin3e458_shape lin3e459_join lin3e459_word lin3e130_cy lin3e460_exit lin3e462_plan lin3e464_plan lin3e465_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition high_credit T total :=
 exists R base it W Rt g its more high,
 old6 Rt place6 W /\ (3*Z.of_nat g=14-tokJ 6 7844 2)%Z /\
 at_row6 Rt=itemsV its (trailR (pending6 entryGap) (den Rt 0inf)) /\
 den W 0inf=itemsV more (den base 0inf) /\ Forall2 inItB more (map toIt rows6) /\
 den base 0inf=itemsV [it] (den R 0inf) /\ inItB it (toIt border6) /\
 den R 0inf=itemsV high (den T 0inf) /\ Forall2 inItB high (map toIt higher_rows) /\
 total=(total6 g its+Z.of_nat (ilen more)+Z.of_nat (ilen [it])+Z.of_nat (ilen high))%Z.
