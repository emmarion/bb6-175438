From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e197_span.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3e107_cfold lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e221_loop lin3e223_place lin3e224_cross lin3e225_short lin3e225_path lin3e226_train lin3e226_space lin3e230_fire lin3e233_middle lin3e232_odd lin3e233_word lin3e233_mark lin3e51_sweepv lin3e233_end lin3e227_start lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition span3 n := exitSize n-2.
Lemma train_scale n :
 exitSize n=S (S (span3 n)) /\ scales3 (third (level n)) (span3 n).
Proof.
 pose proof (far_scales n). pose proof (proj1 (exit_scale n)).
 unfold span3,exitSize,trainExit,scales3,third,childP,qHigh in *.
 unfold upperP,Pnx in *. lia.
Qed.
Definition lastObj p b := OA (dtsN (S (S p))) (N.of_nat b).
Lemma tail3 n b r : tailAt n b r=objsV [lastObj (span3 n) b] r.
Proof.
 unfold tailAt,lin3e197_span.behind,lastObj. rewrite (proj1 (train_scale n)).
 replace (S (S (span3 n))-1) with (S (span3 n)) by lia.
 rewrite dts_train by lia.
 cbn [objsV]. rewrite (dtsN_S (S (span3 n))). cbn [map trainR].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (S (span3 n))))) with (6*Lp (S (span3 n))) by lia.
 reflexivity.
Qed.
Definition afterTrain q p I l b r c :=
 exists W G j, Rep (after3 q p I b) W G /\
 c=cfgS (after3 q p I b) W l j ([S0]^^(N.to_nat G) *> r).
Theorem pass_train n b q s G j h :
 let I:=atOdd q s G in let p:=span3 n in
 scales3 q p -> middle q I -> oddHit q j h (shortOdd q s G) ->
 (p4 p<=Z.of_nat b)%Z ->
 forall l m r, exists dst,
 scene (FO q t1) j l m h (tailAt n b r) -[tm]->* dst /\
 afterTrain q p I l b r dst /\
 exists W Z u X,
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep (after3 q p I b) W Z /\
 dst=cfgS (after3 q p I b) W l u ([S0]^^(N.to_nat Z) *> r) /\
 u+clS (after3 q p I b) W+N.to_nat Z=m+clS (firstOdd q I) X+h+olen1 (lastObj p b).
Proof.
 intros I p A M H B l m r.
 destruct (odd_word q j h s G ltac:(destruct A;lia) H M) as (X & R & C).
 destruct (vobjXC_ok _ _ _ (end3 q p I b A M B) X _ R l m r)
   as (W & Z & u & Y & Run & T).
 rewrite Nat2N.id in Run,T. rewrite C,tail3.
 eexists. split;[exact Run|]. split.
 - exists W,Z,u. exact (conj Y eq_refl).
 - exists W,Z,u,X. exact (conj R (conj Y (conj eq_refl T))).
Qed.
