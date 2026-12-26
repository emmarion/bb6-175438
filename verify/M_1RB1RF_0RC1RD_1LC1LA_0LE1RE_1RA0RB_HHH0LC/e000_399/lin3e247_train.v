From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From L3 Require Import lin3e17_val lin3e20_zone lin3e221_loop lin3e233_mark lin3e233_end lin3e233_pass lin3e232_odd lin3e233_middle lin3e233_word lin3e238_cross lin3e240_size lin3e241_size lin3e243_rear lin3e245_fire lin3e51_sweepv lin3e197_span.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3e107_cfold lin3e190_merge lin3e116_abs lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition span4 n := odd4 n-2.
Lemma train_scale4 n :
 odd4 n=S (S (span4 n)) /\ scales3 (fourthSize (level n)) (span4 n).
Proof.
 pose proof (fourth_scale n) as (H & A & B).
 unfold span4,scales3,odd4,fourthSize,even4,Pnx in *. lia.
Qed.
Lemma tail4 n b r : lin3e243_rear.far3 n b r=objsV [lastObj (span4 n) b] r.
Proof.
 unfold lin3e243_rear.far3,lin3e197_span.behind,lastObj. rewrite (proj1 (train_scale4 n)).
 replace (S (S (span4 n))-1) with (S (span4 n)) by lia.
 rewrite dts_train by lia.
 cbn [objsV]. rewrite (dtsN_S (S (span4 n))). cbn [map trainR].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (S (span4 n))))) with (6*Lp (S (span4 n))) by lia.
 reflexivity.
Qed.
Theorem pass_train4 n b q s G j h :
 let I:=atOdd q s G in let p:=span4 n in
 scales3 q p -> lin3e233_middle.middle q I -> oddHit q j h (shortOdd q s G) ->
 (p4 p<=Z.of_nat b)%Z ->
 forall l m r, exists dst,
 scene (FO q t1) j l m h (lin3e243_rear.far3 n b r) -[tm]->* dst /\
 afterTrain q p I l b r dst /\
 exists W Z u X,
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep (lin3e233_end.after3 q p I b) W Z /\
 dst=cfgS (lin3e233_end.after3 q p I b) W l u ([S0]^^(N.to_nat Z) *> r) /\
 u+clS (lin3e233_end.after3 q p I b) W+N.to_nat Z=m+clS (firstOdd q I) X+h+olen1 (lastObj p b).
Proof.
 intros I p A M H B l m r.
 destruct (odd_word q j h s G ltac:(destruct A;lia) H M) as (X & R & C).
 destruct (vobjXC_ok _ _ _ (end3 q p I b A M B) X _ R l m r)
   as (W & Z & u & Y & Run & T).
 rewrite Nat2N.id in Run,T. rewrite C,tail4.
 eexists. split;[exact Run|]. split.
 - exists W,Z,u. exact (conj Y eq_refl).
 - exists W,Z,u,X. exact (conj R (conj Y (conj eq_refl T))).
Qed.
