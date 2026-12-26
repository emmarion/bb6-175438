From BusyCoq Require Helper TM.
From L3 Require lin3w_wipe.
From L3 Require Import lin3e203_ret lin3e359_return lin3e233_middle lin3e233_word lin3e233_mark lin3e366_train lin3e366_drop lin3e246_phase.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker lin3e107_cfold lin3e190_merge lin3e194_cut lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition upperSizeD q e := sizeD q (e-2).
Definition upperOut q e b r dst l s m G :=
 let I:=atOdd q s G in let z:=upperSizeD q e in
 let f:=nextD z (valueD (e-2) I) b in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 exists y W, Rep (firstOdd q I) W (N.of_nat h) /\
 Z.of_nat y=returnD q (e-2) I (B-(cellsFN F j+h)+cl K1 [0] W+h) /\
 (p4 (S z)<=Z.of_nat y /\ Z.of_nat b-power z<=Z.of_nat f /\
  Z.of_nat f=Z.of_nat b-billD z (valueD (e-2) I))%Z /\
 dst=lin3w_wipe.CHr l [2;y] [Tp] (end_train z f r).
Theorem odd_train q e b r c l s m G :
 scales3 q (e-2) -> (2*power (upperSizeD q e)<=Z.of_nat b)%Z ->
 stoppedOdd q (mk6 *> trainE e b r) c l s m G ->
 exists dst, c -[tm]->* dst /\ upperOut q e b r dst l s m G.
Proof.
 intros S0a Paid (H & M & ->).
 destruct (odd_word q _ _ _ _ ltac:(destruct S0a;lia) H M) as (W & RepW & Eq).
 destruct (train_return q (e-2) _ _ _ b S0a M RepW Paid) as (((Lo & Hi) & Cost) & Path).
 unfold trainE. replace (e-1) with (S (e-2)) by (destruct S0a;lia).
 rewrite Eq.
 match goal with |- context [cfgS _ _ ?left ?j _] =>
   destruct (Path left j r) as (y & (Low & Price) & Run) end.
 rewrite Nat2N.id in Run. eexists. split;[exact Run|].
 exists y,W. split;[exact RepW|]. rewrite Nat2N.id in Price.
 split;[exact Price|]. split;[split;[exact Low|split;[unfold upperSizeD;clear - Cost Hi;lia|exact Cost]]|reflexivity].
Qed.
