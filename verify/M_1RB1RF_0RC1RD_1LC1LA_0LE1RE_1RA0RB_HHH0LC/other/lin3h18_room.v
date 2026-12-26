From L3 Require lin3e368_origin.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h05_origin lin3e137_cnt lin3e224_margin lin3e221_next.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma exact_roomO o n Q :
 6<=level n -> (36*Z.of_nat Q+257+2*Z.of_nat (level n)<=pK (level n))%Z -> 8*Q+45<=lin3e137_cnt.kL (S n) -> roomAtO o n Q.
Proof.
 intros K H1 H2. unfold roomAtO,pairsO,indexO,countO. split.
 - unfold cntA.
   destruct o;cbn [lin3e368_origin.origin];destruct (Nat.even (S n));lia.
 - unfold lin3e224_margin.margin,smallIndex.
   destruct o;cbn [lin3e368_origin.origin];lia.
Qed.
