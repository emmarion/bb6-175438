From BusyCoq Require Helper TM.
From L3 Require Import lin3e203_ret lin3e359_return lin3e233_middle lin3e233_word lin3e233_mark lin3e233_train lin3e366_train lin3e246_phase.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker lin3e107_cfold lin3e190_merge lin3e194_cut.
Import ListNotations.
From L3 Require Import lin3e394_cross lin3e38_lvk lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma enough_cross q e b :
 scales3 q (e-2) -> (power e<=Z.of_nat b)%Z -> chargeD q (e-2)<=b.
Proof.
 intros [H J] B. unfold chargeD,z3. unfold power in B.
 pose proof (lin3e38_lvk.p4_lin (e+3) ltac:(lia)). lia.
Qed.
Definition after_db q e b r dst l s m G :=
 let I:=atOdd q s G in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 exists W, Rep (firstOdd q I) W (N.of_nat h) /\
 lin3e233_middle.middle q I /\
 before_drop q (e-2) I (B-(cellsFN F j+h)+cl K1 [0] W+h) l b r dst.
Theorem odd_cross q e b r c l s m G :
 scales3 q (e-2) -> (power e<=Z.of_nat b)%Z ->
 stoppedOdd q (mk6 *> trainE e b r) c l s m G ->
 exists dst, c -[tm]->* dst /\ after_db q e b r dst l s m G.
Proof.
 intros S0a Paid (H & M & ->).
 destruct (odd_word q _ _ _ _ ltac:(destruct S0a;lia) H M) as (W & RepW & Eq).
 pose proof (cross_only q (e-2) _ _ _ b S0a M RepW (enough_cross q e b S0a Paid)) as Path.
 unfold trainE. replace (e-1) with (S (e-2)) by (destruct S0a;lia).
 rewrite Eq.
 match goal with |- context [cfgS _ _ ?left ?j _] =>
   destruct (Path left j r) as (dst & Run & D) end.
 rewrite Nat2N.id in Run,D. exists dst. split;[exact Run|].
 exists W. exact (conj RepW (conj M D)).
Qed.
