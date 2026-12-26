From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e36_res lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e79_pop lin3e137_cnt lin3e368_origin lin3e451_pairs lin3e705_end lin3e96_ind lin3e706_shape lin3e706_single lin3f01_trail lin3f02_child.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem tail_child n Fb h a t g R c :
 let m:=S n in let k:=level n in
 Nat.even m=false -> leftCount m=1 ->
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 tailAt n (Lres m Fb) h a t g R c ->
 exists dst,c -[tm]->+ dst /\
 atChild m Fb (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) dst.
Proof.
 intros m k E One I N Start. unfold tailAt in Start. cbv zeta in Start.
 pose proof (terminal_index n h a I N) as Z.
 pose proof (final_exp m) as Exp. cbv zeta in Exp.
 fold m in Z. unfold endIndex in Z,Exp. rewrite One in Z,Exp.
 replace (nnL m+1-1) with (nnL m) in Z,Exp by lia.
 fold k m in Start. rewrite Z,One in Start.
 unfold lin3e451_pairs.residual in Start. cbn [seq map] in Start.
 rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start.
 exact (singleton_child m Fb (tailSeed m+1) _ _ c E ltac:(lia) Exp Start).
Qed.
