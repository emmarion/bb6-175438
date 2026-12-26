From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e190_merge lin3e52_even.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e240_count lin3e213_contact lin3e240_finish lin3e249_guard lin3e133_foldv lin3e133_vlife lin3e249_count lin3e249_end lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition through5 q p I g := out5 (p+q) (trainValue4 q p I) g.
Definition word5 p g := 8*Lp p+4*p+14+g.
Theorem frozenV_sweep q p I g :
 scales5 q p -> within5 q I -> (p4 (p+q)<=Z.of_nat g)%Z ->
 StepOKC (waking q I) (fun r=>lin3e52_even.fzV (S p) ([S0]^^(NV p+g) *> r))
    (word5 p g) (through5 q p I g).
Proof.
 intros H M D W G R l n r.
 destruct (wake5_guards _ _ _ H M) as (P & Q & A & B & C & E & _).
 destruct (fzV_fzW p P) as (Y & EY & EF). rewrite EF.
 destruct (counted_V q p Y I g EY P Q A B C E W G R l n r)
   as (X & T & u & J & F & L).
 rewrite (fzWL_len p Y P EY g) in L.
 destruct (behind5 q p I g H M D X T J l u r) as (Z & V & m & U & K & Z0).
 exists Z,V,m. split;[exact U|]. split;[exact (evstep_trans _ _ _ _ F K)|].
 unfold word5,through5. lia.
Qed.
Definition left5 q p D B g l r dst :=
 let s:=through5 q p (value q D) g in
 exists Y V m, Rep s Y V /\
 m+clS s Y+N.to_nat V=B+word5 p g /\
 dst=cfgS s Y l m ([S0]^^(N.to_nat V) *> r).
Theorem pass5 q p D B g l r :
 scales5 q p -> (p4 (p+q)<=Z.of_nat g)%Z -> within5 q (value q D) ->
 ready q D B ->
 exists dst, point q D B l (lin3e52_even.fzV (S p) ([S0]^^(NV p+g) *> r)) -[tm]->* dst /\
 left5 q p D B g l r dst.
Proof.
 intros H G M (J & Z0 & C).
 assert (Q:10<=q) by (destruct H as ((P & K) & _);lia).
 destruct (expose q _ _ _ ltac:(lia) J) as (W & R & E & Eq).
 destruct (frozenV_sweep q p _ g H M G _ _ R l (counter q D B) r) as (Y & V & m & T & Run & L).
 rewrite Nat2N.id in Run,L.
 unfold point. rewrite Eq. eexists. split;[exact Run|].
 exists Y,V,m. split;[exact T|]. split;[|reflexivity].
 change (clS (waking q (value q D)) W=cellsFN (evenF q) (atJ q D)) in E.
 unfold lin3e190_merge.mass in C. lia.
Qed.
