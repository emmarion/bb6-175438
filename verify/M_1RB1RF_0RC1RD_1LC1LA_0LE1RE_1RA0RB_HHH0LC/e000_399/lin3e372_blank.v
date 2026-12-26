From BusyCoq Require Individual62 TM.
From L3 Require lin3e213_train lin3e221_loop lin3e236_turns lin3e255_tick lin3e368_opening lin3e369_depth lin3e372_entry lin3e372_law lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e221_loop lin3e369_depth lin3e236_turns lin3e213_train lin3e368_opening lin3e372_entry lin3e372_law lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition firstStop n (rear:nat -> list _ -> Prop) :=
 exists l v b Rt c mid dst,
 let ka:=level n in let i:=atIndex n in let t:=atWait n in
 (p4 (atSize n)<=Z.of_nat v<=16*p4 (atSize n))%Z /\ rear b Rt /\
 c0 -[tm]->+ c /\ atRow n l v Rt c /\ c -[tm]->+ mid /\
 TowerBoth n (branch n) (atPair n+12) (i+24) (t+6) l Rt
   [root ka 0 0 0] [triple ka i t [] v] mid /\
 mid -[tm]->+ dst /\ atStop n l v Rt dst.
Lemma from_entry n l v b Rt c (rear:nat -> list _ -> Prop) :
 initialTests n -> (p4 (atSize n)<=Z.of_nat v<=16*p4 (atSize n))%Z ->
 rear b Rt -> c0 -[tm]->+ c -> atRow n l v Rt c -> firstStop n rear.
Proof.
 intros Tests V R Run Row.
 destruct (opening_collision _ _ _ _ _ Tests V Row) as (mid & dst & Path).
 exists l,v,b,Rt. exists c,mid,dst. exact (conj V (conj R (conj Run (conj Row Path)))).
Qed.
Lemma lower_price e v : (p4 (S e)<=Z.of_nat v<=16*p4 e)%Z ->
 (p4 e<=Z.of_nat v<=16*p4 e)%Z.
Proof. rewrite fourS. pose proof (four_pos e). lia. Qed.
Local Opaque lin3e366_join.depthD lin3e35_kap.P0K lin3e35_kap.PK lin3e137_cnt.cntA lin3e93_sweep.p4 lin3e226_space.exitSize lin3e223_place.upperP.
