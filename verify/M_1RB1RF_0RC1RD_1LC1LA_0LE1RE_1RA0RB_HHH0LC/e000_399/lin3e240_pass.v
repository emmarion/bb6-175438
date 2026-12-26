From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e190_merge.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e98_frz0 lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e240_count lin3e213_contact lin3e240_guard lin3e240_finish lin3e77_real lin3m2_ahalf lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem frozen_sweep q p I g :
 scales4 q p -> within4 q I -> Nfz p<=g ->
 StepOKC (waking q I) (fun r=>WOv (S p) *> [S0]^^g *> r)
    (length (fzBL p g)) (out4 q p (g-Nfz p) I).
Proof.
 intros H M D W G R l n r.
 destruct (wake_guards _ _ _ H M) as (P & Q & A & B & C & E & _).
 destruct (counted_wake q p I (g-Nfz p) P Q A B C E W G R l n r)
   as (X & T & u & J & F & L).
 replace (Nfz p+(g-Nfz p)) with g in F,L by lia.
 destruct (behind4 q p I (g-Nfz p) H M X T J l u r) as (Y & V & m & U & K & Z0).
 exists Y,V,m. split;[exact U|]. split;[|lia].
 rewrite WOv_fzB by exact P. exact (evstep_trans _ _ _ _ F K).
Qed.
Definition left4 q p D B g l r dst :=
 let I:=value q D in let s:=out4 q p (g-Nfz p) I in
 exists Y V m, Rep s Y V /\
 m+clS s Y+N.to_nat V=B+length (fzBL p g) /\
 dst=cfgS s Y l m ([S0]^^(N.to_nat V) *> r).
Theorem pass4 q p D B g l r :
 scales4 q p -> Nfz p<=g -> (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 ready q D B ->
 exists dst, point q D B l (WOv (S p) *> [S0]^^g *> r) -[tm]->* dst /\
 left4 q p D B g l r dst.
Proof.
 intros H G (A & U) (J & Z0 & C).
 assert (Q:10<=q) by (destruct H;lia).
 pose proof (wake_band _ _ Q A U) as M.
 destruct (expose q _ _ _ ltac:(lia) J) as (W & R & E & Eq).
 destruct (frozen_sweep q p _ g H M G _ _ R l (counter q D B) r) as (Y & V & m & T & Run & L).
 rewrite Nat2N.id in Run,L.
 unfold point. rewrite Eq. eexists. split;[exact Run|].
 exists Y,V,m. split;[exact T|]. split;[|reflexivity].
 change (clS (waking q (value q D)) W=cellsFN (evenF q) (atJ q D)) in E.
 unfold lin3e190_merge.mass in C. lia.
Qed.
