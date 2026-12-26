From BusyCoq Require Individual62.
From L3 Require lin3e137_cnt lin3e216_room lin3e221_loop lin3e358_entry lin3e366_join lin3e371_drain lin3e480_early lin3e499_train lin3e500_amount lin3e500_join lin3e91_chain lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e216_room lin3e480_early lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e499_train lin3e500_amount lin3e500_join lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paid36 n Fb R d src :=
 let ka:=level n in
 amount_ok ka 20 3 /\ exists j h, saved_budget ka j h d /\ saved_paid n Fb R 20 3 j h src.
Theorem third_paid n Fb R d src : 6<=level n ->
 returned28 n Fb R d src -> paid36 n Fb R d src.
Proof.
 intros K H. destruct (from_return n Fb R d src K H) as (A & j & h & F & Path).
 set (ka:=level n) in *.
 assert (J:3<=j).
 { destruct F as ((Q & _) & _).
   pose proof (compare_p4 1 (S (throughD ka (depthD ka))) ltac:(lia)) as B.
   change (4<=p4 (S (throughD ka (depthD ka))))%Z in B. clear - Q B. lia. }
 assert (L:20+16<=cntA (S n) false)
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 split;[exact A|]. exists j,h. split;[exact F|].
 exact (pay_saved n Fb R 20 3 j h src K ltac:(lia) ltac:(lia) ltac:(lia) L (proj1 A) J
   (progress_evstep _ _ _ Path)).
Qed.
Theorem regular_paid36 n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 paid36 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (third_paid n _ _ _ _ K (regular_return28 n gd R e K D G)).
Qed.
Local Opaque depthD throughD p4 lin3e35_kap.PK lin3e35_kap.P0K.
