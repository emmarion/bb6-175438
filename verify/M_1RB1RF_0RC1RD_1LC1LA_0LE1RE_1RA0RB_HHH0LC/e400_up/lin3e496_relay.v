From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e213_pair lin3e92_inv lin3e220_merge lin3e494_front lin3e486_front lin3e222_guard lin3e222_child lin3e222_pair lin3e38_cyc lin3e496_fund lin3e223_lower lin3e223_place lin3e223_token lin3e223_return lin3e223_eight lin3e492_band lin3e496_place lin3e494_cycle lin3e224_rear lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition four_pairs ka i l :=
 let j:=i+8 in two_in ka (i+6) (two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
Theorem through_relay ka i t s m g l r z :
 6<=ka -> 2*(2+t)+5<=i -> i+14<=12*ka -> 2+t+4<=9 ->
 carryData ka i t s m ->
 upperP ka+5<=z -> (p4 z<=2*Z.of_nat (afterChild ka g))%Z ->
 let j:=i+8 in let d:=S (S t) in let w:=produced ka j d in
 let y:=upperRemainder ka s g in let R:=nextRear ka y r in let f:=newGap ka j d s m in
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (4100<=w /\ Z.of_nat w=cycleGap ka j (2+d)) /\
 (ccUK ka<=Z.of_nat f /\ p4 (upperP ka)<=2*Z.of_nat (afterChild ka f))%Z /\
 exists rho b, paidM ka (j+6) (S (S (2+d))) rho b /\
 ascent ka (four_pairs ka i l) (stripe ka (i+6) d) s m g r -[tm]->+
 mergedM ka l (stripe ka (j+6) (S (S d))) w (olderGap ka f R) rho b.
Proof.
 intros H I J B C D Paid j d w y R f. assert (K:3<=ka) by lia.
 pose proof (placed_gap ka i t H ltac:(lia) ltac:(lia)) as E.
 pose proof (proj2 (cycle_bounds ka i (2+t) _ H ltac:(lia)
    ltac:(unfold expOK;lia) ltac:(lia) E)) as U.
 pose proof (proj1 (upper_from_bound _ _ _ _ _ _ K U C)) as T.
 destruct (place_upper ka (four_pairs ka i l) (stripe ka (i+6) d) s m g r z
    K (proj1 C) D Paid) as (A & P & Q).
 fold (upperRemainder ka s g) in A,P,Q. fold y in A,P,Q.
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_token ka (i+6) d (bigToken s m) y L r H
    ltac:(unfold d;lia) ltac:(unfold d;lia) T) as (G & _ & Place).
 replace (i+6+2) with j in G,Place by (unfold j;lia).
 assert (F:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (early_cycle ka j d (upperReturn ka j d s m) l R (upperP ka)
   H ltac:(unfold j,d;lia) ltac:(unfold j;lia) ltac:(unfold d;lia) F G)
    as (X & Y & rho & b & Cost & Go).
 split;[exact (conj A P)|]. split;[exact X|]. split;[exact Y|].
 exists rho,b. split;[exact Cost|].
 eapply progress_trans;[exact Q|]. eapply progress_trans;[exact Place|exact Go].
Qed.
