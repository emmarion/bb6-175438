From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e359_end lin3e480_early lin3e360_open lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e220_merge lin3e222_guard lin3e222_child lin3e223_place lin3e203_ret lin3e370_initial lin3e494_front lin3e223_cycle lin3e222_pair lin3e494_join lin3e496_relay lin3e223_lower lin3e223_return lin3e223_eight lin3e224_rear lin3e38_cyc lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paid28 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x, let g:=cycleRear ka 12 1 W in let w:=produced ka 20 3 in
 let y:=upperRemainder ka s g in let a:=newGap ka 20 3 s x in
 let r:=nextRear ka y (mk6 *> end_train z f R) in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\ carryData ka 12 1 s x /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (4100<=w /\ Z.of_nat w=cycleGap ka 20 5) /\
 (ccUK ka<=Z.of_nat a /\ p4 (upperP ka)<=2*Z.of_nat (afterChild ka a))%Z /\
 exists rho b, paidM ka 26 7 rho b /\
 src -[tm]->+ mergedM ka (from_index (S n) Fb 28) (stripe ka 26 5) w (olderGap ka a r) rho b.
Lemma peel_four n Fb :
 from_index (S n) Fb 20 = four_pairs (level n) 12 (from_index (S n) Fb 28).
Proof.
 unfold from_index.
 replace (cntA (S n) false-20) with (8+(cntA (S n) false-28))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 reflexivity.
Qed.
Theorem second_paid n Fb R d src : 6<=level n ->
 paid20 n Fb R d src -> paid28 n Fb R d src.
Proof.
 intros K (f & W & s & x & Far & _ & (L & _) & C & Run).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 rewrite peel_four in Run.
 destruct (through_relay ka 12 1 s x (cycleRear ka 12 1 W) (from_index (S n) Fb 28)
    (mk6 *> end_train z f R) z K ltac:(lia) ltac:(lia) ltac:(lia) C (proj1 (wideD ka)) L)
  as (U & G & P & rho & b & Pay & Path).
 exists f,W,s,x. split;[exact Far|]. split;[exact C|]. split;[exact U|].
 split;[exact G|]. split;[exact P|]. exists rho,b. split;[exact Pay|].
 eapply progress_trans;[exact Run|exact Path].
Qed.
Theorem regular_relay n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 paid28 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (second_paid n _ _ _ _ K (regular_twenty n gd R e K D G)).
Qed.
