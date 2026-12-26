From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e51_wakef lin3e93_frz lin3e240_wake lin3e201_budget lin3e126_frz2 lin3e51_vbf lin3e233_middle.
Import ListNotations.
From L3 Require Import lin3e292_room lin3e51_blife lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pad p := 8*Lp p+4*p+16-rl (Tp::T1::fzr (S p)).
Lemma even_space p : 20<=p ->
 exists Y, Tp::T1::Y=enc (phiO p (2*Lp p-2)) /\
 fzr (S p)=T0::T1::Y /\
 pad p+rl (Tp::T1::Y)=8*Lp p+4*p+9.
Proof.
 intro P. destruct (fzr_split (S p) ltac:(lia)) as (Y & E & F).
 replace (S p-1) with p in E by lia.
 exists Y. split;[exact E|]. split;[exact F|].
 pose proof (clO_le p (2*Lp p-2)) as H. unfold clO in H. rewrite <-E in H.
 pose proof (lin3e51_blife.Lp_ge p). unfold pad. rewrite F. cbn [rl rtl] in *. lia.
Qed.
Definition fuel q := 4*(mk2 (2*q+1) q+1)+32*q+40.
Definition light q := 4*(mf q+1)+12*q+12.
Lemma fuel_bounds q p I : separation q p -> lin3e233_middle.middle q I ->
 fuel q+3<=6*Lp p /\ light q+6<=6*Lp (S p) /\
 (Z.of_nat (fuel q)+6<=4*I+2 /\
 2*I+Z.of_nat (light q)+50<=8*p4 q /\ 8<=I)%Z.
Proof.
 intros S0 M. destruct (ranges _ _ _ S0 M) as (A & B & C & D & E & F & H).
 unfold debit in A. unfold wakeCost in F. unfold fuel,light. lia.
Qed.
