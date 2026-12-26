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
From L3 Require Import lin3e137_cnt lin3e368_origin lin3e451_pairs lin3e96_ind lin3e330_five lin3h94_tail lin3e79_pop lin3h94_fold lin3e760_fold.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem met_final_foldO o n Fb h a t g R c :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCountO o m=1 ->
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 tailAtO o n (Lres m Fb) h a t g R c ->
 exists dst,c -[tm]->+ dst /\
  metFold m Fb (tailSeedO o m+1) (trlG k g (finalPlanO o n h)) (rearRunsO o n h a t g R) dst.
Proof.
 intros m k E One I N Start. unfold tailAtO in Start. cbv zeta in Start.
 pose proof (terminal_indexO o n h a I N One) as Z.
 pose proof (final_expO o m E One) as Exp. cbv zeta in Exp.
 fold m in Z. fold k m in Start. rewrite Z,One in Start.
 unfold residual in Start. cbn [seq map] in Start.
 rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start.
 pose proof (retain_single m Fb (tailSeedO o m+1) (trlG k g (finalPlanO o n h))
   (rearRunsO o n h a t g R) c E ltac:(lia) Start) as H.
 exact (met_singleton_fold m Fb (tailSeedO o m+1) _ _ _ E Exp H).
Qed.
