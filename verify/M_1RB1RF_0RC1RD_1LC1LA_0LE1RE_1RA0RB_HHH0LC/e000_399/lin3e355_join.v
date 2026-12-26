From L3 Require lin3e218_pair lin3e223_five lin3e224_rear lin3e354_opening lin3e355_offset lin3e355_pair.
From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e137_cnt.cntA.
Local Opaque lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e96_ind.Lres.
Local Opaque lin3e96_ind.nnL lin3e94_trunc.TrS.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque lin3e236_deposit.depositSize lin3e98_frz0.Nfz.
From L3 Require Import lin3e354_opening lin3e218_pair lin3e224_rear lin3e355_pair lin3e355_offset lin3e223_five.
Local Open Scope nat_scope.
Lemma first_arith (x h v g c:Z) :
 (x mod 4=(v+g+c) mod 4 -> c mod 4=1 ->
  (x+h) mod 4=(v+g+h+1) mod 4)%Z.
Proof. intros. lia. Qed.
Theorem sum_six v g h s m :
 ready_pair 1 5 1 v g h -> carryData 5 9 0 s m ->
 first_sum v g h s=((Z.of_nat v+Z.of_nat g+Z.of_nat h+1) mod 4)%Z.
Proof.
 intros H C.
 exact (first_arith _ _ _ _ _ (first_four 1 5 1 v g h 9 0 s m H
   (gates_five 9 0 ltac:(lia) ltac:(lia) ltac:(lia)) C)
   (offset_five (proj1 (proj2 (proj2 H))))).
Qed.
