From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e51_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3c3_marker.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e82_tok lin3e216_room lin3e214_end lin3e213_train lin3e213_contact lin3e203_ret lin3e213_pair lin3e136_gap lin3e359_return lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition endHeight q p := S (p+q).
Definition endValue q p d := dvValue (p+q) (trainOut q p d).
Definition endToken q p d B :=
 let e:=endHeight q p in
 (Z.of_nat (B+trainMass p+10)+endValue q p d+p4 (S e)-4*Z.of_nat e-3)%Z.
Theorem train_stop q p d B l f r :
 10<=p -> p+3<=q<=2*p ->
 (p4 q<=2*d /\ 2*d<3*p4 q)%Z ->
 ready q d B ->
 let e:=endHeight q p in let V:=endValue q p d in
 (power e<=Z.of_nat f)%Z ->
 exists y b, (p4 (S e)<=Z.of_nat y /\ Z.of_nat y=endToken q p d B /\
 Z.of_nat f-power e<=Z.of_nat b /\ Z.of_nat b=Z.of_nat f-debtR e V)%Z /\
 point q d B l (mk6 *> end_train p f r) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (trainE e b r).
Proof.
 intros P Q (L & U) Ready e V G.
 assert (A:10<=p /\ p<=q<=2*p) by lia.
 pose proof (base_range q).
 assert (D:(2*value q d<3*p4 q)%Z) by (unfold value;lia).
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as Scale. rewrite !fourS in Scale.
 assert (ScaleR:reserve q p d /\ 28*q+36<=lin3e213_train.gap (p-1)).
 { pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as T. rewrite <-p4_eq in T.
   pose proof (gapZ (p-1)) as Y. replace (S (p-1)) with p in Y by lia.
   unfold reserve,value. lia. }
 set (b:=Z.to_nat (p4 p)).
 assert (EB:Z.of_nat b=p4 p) by (unfold b;pose proof (four_pos p);lia).
 set (t:=f-b).
 assert (J:10<=e) by (unfold e,endHeight;lia).
 assert (Eq:f=b+t).
 { assert (F:(p4 p<=power e)%Z) by (unfold power;rewrite <-p4_eq;apply compare_p4;unfold e,endHeight;lia).
   unfold t. lia. }
 set (s:=endpart b ([S0]^^t *> r)).
 assert (Chain:exists last,point q d B l (trainR (dts p) s) -[tm]->* last /\
    tailState q p d B l s last).
 { destruct p as [|p];[lia|]. replace (S p-1) with p in ScaleR by lia.
   destruct (across_train q p d B l s _ (conj (proj1 ScaleR) (conj Ready eq_refl)) (proj2 ScaleR))
    as (mid & last & Run & _ & Step & Tail).
   exists last. exact (conj (evstep_trans _ _ _ _ Run Step) Tail). }
 destruct Chain as (last & Run & Tail).
 pose proof Tail as (_ & Positive & _).
 destruct (cross_dv q p d B l b ([S0]^^t *> r) last A D ltac:(lia) Tail)
    as (dst & Path & W & N & m & RepW & Len & ->).
 assert (Costs:(12*Z.of_nat e<=V-Z.of_nat b /\ V<=p4 (S e))%Z).
 { pose proof (lin3e214_end.upper _ _ _ A D).
   pose proof (compare_p4 p (p+q) ltac:(lia)).
   pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as T. rewrite <-p4_eq in T.
   pose proof (four_pos 0).
   unfold V,endValue,dvValue,e,endHeight. rewrite !fourS. lia. }
 destruct (pay_down e V b f J Costs G) as (Room & Cost & Dead).
 assert (RepE:Rep (KE,[0],e,(V-Z.of_nat f)%Z) W (N.of_nat (N.to_nat N+t))).
 { destruct RepW as (E & F & Z0 & Z1). split;[exact E|]. split;[exact F|]. split;[exact Z0|].
   unfold nextV in Z1. unfold V,endValue. lia. }
 destruct (death_E 0 e _ W _ ltac:(lia) RepE ltac:(lia) ltac:(lia) Dead l m r)
    as (y & Step & Out).
 exists y,(Z.to_nat (gdead e (V-Z.of_nat f))).
 split.
 - unfold endToken. fold e V. unfold gdead,debtR in *. lia.
 - rewrite split_train by lia. unfold endpart. rewrite Eq at 1. rewrite zsplit.
   eapply evstep_trans;[exact Run|]. eapply evstep_trans;[exact Path|].
   rewrite Nat2N.id,zsplit in Step. exact Step.
Qed.
