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
From L3 Require Import lin3e37_lean lin3e79_pop lin3e137_cnt lin3e368_origin lin3e451_pairs lin3e478_moves lin3e705_end lin3e96_ind lin3e330_five lin3e706_join lin3e706_shape lin3e706_single lin3e710_plan lin3e332_append.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem keep_single n Fb h a t c g R :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCount m=1 ->
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 lastWith n (Lres m Fb) h a t g R c ->
 exists dst,c -[tm]->+ dst /\ atFold m Fb 3 (L6K k) (rearRuns n h a t g R) dst.
Proof.
 intros m k E One I N Start.
 unfold lastWith in Start. fold m k in Start.
 pose proof (terminal_index n h a I N) as Z.
 pose proof (final_exp m) as Exp. cbv zeta in Exp.
 fold m in Z. unfold endIndex in Z,Exp. rewrite One in Z,Exp.
 replace (nnL m+1-1) with (nnL m) in Z,Exp by lia.
 fold k m in Start. rewrite Z,One in Start.
 unfold residual in Start. cbn [seq map] in Start.
 rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start.
 pose proof (retain_single m Fb (tailSeed m+1) (trlG k g (finalPlan n h))
   (rearRuns n h a t g R) c E ltac:(lia) Start) as H.
 destruct (singleton_fold m Fb (tailSeed m+1) _ _ _ E Exp H) as (dst & Run & End).
 assert (P:finalPlan n h<>[]).
 { intro J. apply (f_equal (@length _)) in J. unfold finalPlan in J. rewrite plan_length in J. discriminate. }
 rewrite (reset_G k g _ P) in End. unfold tailSeed in End. rewrite E,One in End.
 exists dst. exact (conj Run End).
Qed.
