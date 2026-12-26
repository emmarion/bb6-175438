From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e36_res lin3e92_inv lin3e83_law lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e137_cnt lin3e368_origin lin3e478_moves lin3e96_ind lin3e196_train lin3e452_place lin3e453_spec lin3e453_join lin3e455_front lin3e477_index lin3e477_pair lin3e705_end lin3e706_shape lin3e221_loop lin3f01_trail.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pair_index n h a :
 let m:=S n in let k:=level n in
 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false -> leftCount m=2 ->
 a+2*turnsLeft m h=nnL m-1 /\ 5<=nnL m /\ i0K k+(nnL m-3)+2=last_index m false.
Proof.
 intros m k A4 I N Two. destruct (turns_spec m h N) as (U1 & T).
 pose proof (stack_eq m) as Z. change (S m+2) with k in Z.
 unfold firstIndex,origin,last_index in *. cbv zeta in T. lia.
Qed.
Theorem pair_pinch n Fb h a t g R c :
 let m:=S n in let k:=level n in
 let ms:=plan k (tailOffset m) (turnsLeft m h-1) in
 let i:=i0K k+(nnL m-3) in
 Nat.even m=false -> leftCount m=2 -> 4<=a ->
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 tailAt n (Lres m Fb) h a t g R c ->
 exists dst gz,c -[tm]->+ dst /\ (3*Z.of_nat gz=14-tokJ k (i+2) 2)%Z /\
  Swept m Fb (last_side k gz (remaining_side k i 4 (trlG k g ms)
     (runsL k (trlO k (i0K k+(a-2)) t g [] ms) R))) dst.
Proof.
 intros m k ms i E Two A4 I N Start.
 destruct (pair_index n h a A4 I N Two) as (Ea & N5 & Li). fold m k in Ea,N5,Li.
 unfold tailAt in Start. cbv zeta in Start. fold m k ms in Start.
 rewrite Ea,Two in Start. unfold tailSeed in Start. rewrite E,Two in Start.
 change (2*2-1+1) with 4 in Start.
 pose proof (last_pair_split m false) as (Z & _). cbv zeta in Z. rewrite E in Z.
 replace (m+3) with k in Z by (unfold k,level,m;lia). rewrite <-Li in Z.
 destruct (zero_to_pinch m Fb (nnL m-1) 4 (trlG k g ms) (runsL k (trlO k (i0K k+(a-2)) t g [] ms) R) c
   ltac:(lia) ltac:(lia)) as (mid & P & TZ).
 - unfold expOK. lia.
 - replace (nnL m-1-2) with (nnL m-3) by lia. exact Z.
 - exact Start.
 - assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite E;reflexivity).
   destruct (sweep_zero m Fb (nnL m-1) 4 _ _ mid O TZ) as (gz & G & Sw).
   replace (nnL m-1-2) with (nnL m-3) in G,Sw by lia.
   exists mid,gz. exact (conj P (conj G Sw)).
Qed.
