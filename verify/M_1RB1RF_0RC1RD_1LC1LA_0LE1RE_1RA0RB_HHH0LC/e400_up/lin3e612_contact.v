From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e51_blife lin3r_round lin3k_phi lin3b1_jump lin3e138_life1 lin3e136_gap lin3e82_word lin3e107_cfold lin3e51_wakef lin3e51_vbf lin3e213_train lin3e401_scale lin3e401_first lin3e612_core lin3e44_reach lin3e93_sweep lin3e612_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition waiting q p I :=
 ((-I-1+4*p4 q)/2-Z.of_nat (6*Lp p-3))%Z.
Lemma rear_split_one p : 2<=p ->
 exists Y N, Tp::T1::Y=enc (phiO p (2*Lp p-2)) /\
 fzr (S p)=T0::T1::Y /\ N+rl (Tp::T1::Y)=8*Lp p+4*p+9.
Proof.
 intro P. destruct (fzr_split (S p) ltac:(lia)) as (Y & A & E).
 replace (S p-1) with p in A by lia.
 exists Y,(8*Lp p+4*p+9-rl (Tp::T1::Y)). split;[exact A|]. split;[exact E|].
 pose proof (clO_le p (2*Lp p-2)). pose proof (lin3e51_blife.Lp_ge p).
 unfold clO in *. rewrite A. lia.
Qed.
Theorem at_one q p I W G l n :
 64<=p -> far_scale q (S p) -> enoughV q (S p) I -> bres I=1 ->
 Rep (KV,[0],q,I) W G ->
 exists T U m, Rep (KE,[],q,waiting q p I) T U /\
 cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB (S p) ([S1] *> 0inf)) -[tm]->*
 cfgS (KE,[],q,waiting q p I) T l m ([S0]^^(N.to_nat U) *> fbehind1 p 0 0inf).
Proof.
 intros P (_ & Q & D) (_ & Low & High) M R.
 pose proof (mvn_margin q p P Q) as Z0.
 pose proof (p4_Lp p) as LP. rewrite fourS in LP.
 rewrite (fourS (S (S p))),(fourS (S p)),(fourS p) in Low,High.
 rewrite (fourS q) in High.
 assert (V:lval [0] q I=(I+1)%Z).
 { unfold lval. rewrite M. change (hv [0]) with 0%Z. lia. }
 destruct (landingC KV [0] q I W G R ltac:(lia)) as (X & NE & L & E & T & Path).
 rewrite M in E,Path.
 destruct (rear_split_one p ltac:(lia)) as (Y & N & F & Eq & J).
 unfold cost1 in Z0.
 destruct (frozen_one_hd p Y ltac:(lia) F N 0 J 0 X ltac:(lia) NE ltac:(lia)
    ltac:(rewrite L,<-p4_eq;lia) ltac:(rewrite L;lia))
    as (Z1 & k & c & _ & _ & H & A & B & Run).
 rewrite L in H,A,B. rewrite <-p4_eq in A.
 specialize (Run l).
 destruct (Path l n (fzB (S p) ([S1] *> 0inf))) as (a & Step & _).
 specialize (Run a 0inf). rewrite lin3e44_reach.zeros_blank in Run.
 exists Z1,(N.of_nat (6*Lp p-3-c)),(3*k+a). split.
 - unfold Rep. split;[intro K;rewrite K in H;cbn in H;lia|].
   split;[exact H|]. split;[reflexivity|]. unfold waiting. lia.
 - rewrite Nat2N.id. eapply evstep_trans;[exact Step|].
   unfold fzB. rewrite Eq. exact Run.
Qed.
