From L3 Require lin3e83_law.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e224_margin lin3e221_loop lin3e224_class lin3e221_next lin3e369_depth lin3e368_origin lin3e236_fresh lin3e229_window lin3e137_cnt lin3e371_drain lin3e366_join lin3e36_res lin3e226_space lin3e372_range lin3e368_opening.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition atPair n := 18-2*origin (branch n).
Definition atIndex n := 20-3*origin (branch n).
Definition atWait n := 3-origin (branch n).
Definition atSize n := if branch n then exitSize n else throughD (level n) (depthD (level n)).
Definition atRow n l v Rt c :=
 let ka:=level n in
 TowerBoth n (branch n) (atPair n) (atIndex n) (atWait n) l Rt [root ka 0 0 0] [freshL [] v] c.
Definition initialTests n :=
 let ka:=level n in
 window ka (atIndex n) (atWait n) 5 /\ lifts ka 3.
Lemma initial_scale n : shortScale n (atSize n).
Proof. unfold atSize. destruct (branch n);[apply irregular_scale|apply regular_scale]. Qed.
Lemma initial_space n : 2*(atPair n+12)<=cntA (S n) (branch n).
Proof.
 pose proof (kL_ge (S n)). unfold atPair,origin,cntA.
 destruct (branch n), (Nat.even (S n));lia.
Qed.
Lemma lifts_six : lifts 6 3.
Proof.
 intros a H. assert (A:(a=0 \/ a=1 \/ a=2 \/ a=3)%N) by lia.
 destruct A as [E | [E | [E | E]]];subst a;vm_compute;reflexivity.
Qed.
Lemma initial_tests_six : initialTests 2.
Proof.
 split;[|exact lifts_six].
 change (window 6 20 3 5). unfold window,largeExp,lin3e224_margin.margin,smallIndex,lin3e83_law.pK.
 pose proof (PZ 6 ltac:(lia)). pose proof (lZ 6 ltac:(lia)). lia.
Qed.
