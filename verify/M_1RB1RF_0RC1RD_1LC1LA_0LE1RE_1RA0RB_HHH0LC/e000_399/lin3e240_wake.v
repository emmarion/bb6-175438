From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any lin3e51_wakef lin3e82_word lin3e93_frz lin3e98_frz0 lin3e133_frzb lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wakeCost q := 4*(mf q+1)+32*q+8.
Definition wakeF q I := (-2*I-4+4*p4 q)%Z.
Lemma wake_cases p N g X I :
 1<=p -> N+rl (Tp::T1::fzr p)=8*Lp p+4*p+12 ->
 let q:=length X in
 1<=q -> (8<=Ew X)%Z -> (Eh [] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (wakeCost q)+4<=8*p4 q)%Z ->
 wakeCost q<=6*Lp p -> (Z.of_nat (wakeCost q)<=wakeF q I)%Z ->
 exists Z k c, Z<>[] /\ length Z=q /\ hok [0%nat]=true /\
 (Eh [0%nat] Z+Z.of_nat c=wakeF q I)%Z /\ c<=wakeCost q /\
 forall l n r, cfgK KE [] X l n ([S0]^^(bres I) *> fzB p ([S0]^^(N+g) *> r)) -[tm]->*
 cfgK KE [0%nat] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehind p g r).
Proof.
 intros P E q Q H V U R B.
 unfold wakeCost,wakeF,q in *. rewrite p4_eq in U,B |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (frozen_tE_g0_law_nil p P N g E X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Y & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   intros. apply progress_evstep. apply Run.
 - destruct (frozen_tE_g1_law_nil p P N g E X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Y & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (frozen_tE_g2_law_nil p P N g E X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Y & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (frozen_tE_g3_law_nil p P N g E X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Y & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
Qed.
