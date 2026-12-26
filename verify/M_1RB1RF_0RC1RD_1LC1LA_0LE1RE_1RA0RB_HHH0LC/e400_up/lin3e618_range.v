From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e197_guard.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e476_step lin3e584_plan lin3e597_height lin3e605_dispatch lin3e605_split lin3e93_sweep lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e618_gap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 minGap thrD.
Lemma lower_auto k bare q :
 contactHeight k+3<=reserve_at bare q ->
 10<=farSize bare q /\ altitude k 1<=3*farSize bare q.
Proof.
 intro H. destruct (first_cost k) as [A B].
 unfold farSize,reserve_at in *. destruct bare;lia.
Qed.
Definition sizeLimit (bare:bool) e := e-(if bare then 5 else 4).
Lemma range_test k bare q gd :
 let e:=altitude k 1 in
 inRange k bare q gd <->
 contactHeight k+3<=reserve_at bare q /\ q<=sizeLimit bare e /\
 (Z.of_nat gd<=p4 (e-3))%Z.
Proof.
 intros e. split.
 - intros (H & G & _ & _ & F).
   split;[exact H|]. split;[|exact G]. unfold sizeLimit,e. unfold farSize in F. destruct bare;lia.
 - intros (H & F & G). split;[exact H|]. split;[exact G|].
   destruct (lower_auto k bare q H) as [A B]. split;[exact A|]. split;[exact B|].
   unfold sizeLimit,e in F. unfold farSize in *. destruct bare;lia.
Qed.
Definition priceLimit m bare q :=
 let e:=altitude (level m) 1 in
 (p4 (e-3)-foldChange bare q-minGap m+thrD m)%Z.
Definition fitsExcursion m bare q total I :=
 let k:=level m in
 contactHeight k+3<=reserve_at bare q /\ q<=sizeLimit bare (altitude k 1) /\
 (Z.of_nat total+I<=priceLimit m bare q)%Z.
Theorem sweep_test m bare q total I gd :
 Z.of_nat gd=entryGap m bare q total I ->
 (inRange (level m) bare q gd <-> fitsExcursion m bare q total I).
Proof.
 intro E. rewrite range_test. unfold fitsExcursion,priceLimit. unfold entryGap in E.
 cbv zeta. rewrite E. intuition lia.
Qed.
