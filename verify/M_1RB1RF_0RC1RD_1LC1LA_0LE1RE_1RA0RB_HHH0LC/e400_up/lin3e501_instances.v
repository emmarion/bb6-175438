From L3 Require lin3e221_loop lin3e358_entry lin3e366_join lin3e371_drain lin3e480_early lin3e500_instances lin3e500_join lin3e500_rise lin3e501_rule lin3e91_chain lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e480_early lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e500_join lin3e500_rise lin3e501_rule lin3e500_instances lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition raised36 n Fb R d src :=
 let ka:=level n in
 exists j h, saved_budget ka j h d /\ saved_rise n Fb R 20 3 j h src.
Theorem third_rise n Fb R d src : 6<=level n ->
 paid36 n Fb R d src -> raised36 n Fb R d src.
Proof.
 intros K (A & j & h & B & Paid). exists j,h. split;[exact B|].
 destruct (first_tests (level n) 2 K ltac:(lia)) as [U W].
 exact (rise_saved n Fb R 20 3 j h src 7 K ltac:(lia) ltac:(lia) U W A Paid).
Qed.
Theorem regular_raised36 n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 raised36 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (third_rise n _ _ _ _ K (regular_paid36 n gd R e K D G)).
Qed.
Local Opaque depthD throughD p4 lin3e35_kap.PK lin3e35_kap.P0K.
