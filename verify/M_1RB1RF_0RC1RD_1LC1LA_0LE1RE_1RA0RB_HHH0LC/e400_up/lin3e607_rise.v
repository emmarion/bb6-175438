From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e500_join lin3e221_loop lin3e500_amount lin3e500_price lin3e137_cnt lin3e216_room lin3e366_join lin3e371_drain lin3e607_train lin3e500_rise lin3e501_rule lin3e607_joinv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem tag_input n Fb R d lim src :
 6<=level n -> tag28 n Fb R d lim src ->
 let ka:=level n in
 amount_ok ka 20 3 /\
 exists j h, within lim h /\ saved_budget ka j h d /\ src -[tm]->+ saved_input n Fb R 20 3 j h.
Proof.
 intros K (f & W & s & x & u & v & j & h & Max & (Far & _) & _ & C & Small & B & (J & H & V & _) & Path) ka.
 fold ka in K,C,Far,J,H,V,Small,B,Path.
 split;[exact (amount_from_child ka 20 3 u v K ltac:(lia) C)|].
 exists j,h. split;[exact Max|]. split.
 - unfold saved_budget. cbv zeta. split;[split;[exact J|]|clear - H Far;lia].
   rewrite V. exact (train_price _ _ _ _ _ K Small B).
 - unfold saved_input. rewrite (saved_exact ka 20 3 u v K ltac:(lia) C) in Path. exact Path.
Qed.
Theorem tag_rise n Fb R d lim src : 6<=level n ->
 tag28 n Fb R d lim src ->
 exists j h,within lim h /\ saved_budget (level n) j h d /\ saved_rise n Fb R 20 3 j h src.
Proof.
 intros K H. destruct (tag_input n Fb R d lim src K H) as (A & j & h & Max & F & Path).
 set (ka:=level n) in *.
 assert (J:3<=j).
 { destruct F as ((Q & _) & _).
   pose proof (compare_p4 1 (S (throughD ka (depthD ka))) ltac:(lia)) as B.
   change (4<=p4 (S (throughD ka (depthD ka))))%Z in B. clear - Q B. lia. }
 assert (L:20+16<=cntA (S n) false)
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 exists j,h. split;[exact Max|]. split;[exact F|].
 pose proof (pay_saved n Fb R 20 3 j h src K ltac:(lia) ltac:(lia) ltac:(lia) L (proj1 A) J
   (progress_evstep _ _ _ Path)) as Paid.
 destruct (first_tests (level n) 2 K ltac:(lia)) as [U W].
 exact (rise_saved n Fb R 20 3 j h src 7 K ltac:(lia) ltac:(lia) U W A Paid).
Qed.
