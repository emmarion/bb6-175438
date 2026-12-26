From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3c3_marker lin3e203_ret lin3e213_contact lin3e213_pair lin3e213_train lin3e214_end lin3e38_lvk lin3e216_room lin3e82_tok lin3e51_wake lin3d25_train lin3e371_end lin3e107_cfold lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition exposed e (J:Z) mass l r c :=
 exists W G n, Rep (KE,[0],e,J) W G /\
 n+cl KE [0] W+N.to_nat G=mass /\ c=cfgK KE [0] W l n ([S0]^^(N.to_nat G) *> r).
Theorem expose_train q p d B l f r :
 10<=p -> p+3<=q<=2*p ->
 (p4 q<=2*d /\ 2*d<3*p4 q)%Z ->
 ready q d B ->
 let e:=endHeight q p in let V:=endValue q p d in
 (p4 p<=Z.of_nat f)%Z ->
 (p4 e<=V<=p4 (S e))%Z /\
 exists dst,point q d B l (mk6 *> end_train p f r) -[tm]->* dst /\
 exposed e (V-Z.of_nat f) (B+trainMass p+(10+f)) l r dst.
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
 assert (Eq:f=b+t) by (unfold t;lia).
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
 split.
 - pose proof (lin3e214_end.upper _ _ _ A D).
   unfold V,endValue,dvValue,e,endHeight. rewrite !fourS. pose proof (four_pos 0). lia.
 - eexists. split.
   + rewrite split_train by lia. unfold endpart. rewrite Eq at 1. rewrite zsplit.
     eapply evstep_trans;[exact Run|exact Path].
   + exists W,(N.of_nat (N.to_nat N+t)),m.
     split.
     * destruct RepW as (E & F & Z0 & Z1). split;[exact E|]. split;[exact F|]. split;[exact Z0|].
       unfold nextV in Z1. unfold V,endValue. lia.
     * rewrite Nat2N.id. split;[lia|rewrite zsplit;reflexivity].
Qed.
