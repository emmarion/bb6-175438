From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d23_casc.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e51_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3e17_any lin3s7_blk.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3d31_child lin3d25_comp lin3d27_death lin3e79_room lin3e225_born lin3d31_death lin3e197_dash lin3e204_digits lin3w_episodes lin3d0_closure.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition afterReturn p l t W g r :=
 cfgR l (3+t) (enc (2::dg W))
  ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> [S0]^^g *> r)).
Definition chargeChild p c := (Z.of_nat c+Uout p+Kd p)%Z.
Lemma restore W : lin3d23_casc.wfold (lin3k_phi.stk (1::dg W)) [Tp]=enc (2::dg W).
Proof.
 unfold lin3d23_casc.wfold. change (fw (lin3k_phi.stk (1::dg W)) [Tp]=enc (2::dg W)).
 erewrite fw_walk by (apply walk_stk;[discriminate|reflexivity]).
 cbn [tl0 inc_head]. rewrite app_nil_r. reflexivity.
Qed.
Theorem unequal_return q d B p A t c G :
 2<=p -> (0<value q d)%Z -> collisionData q d B p A t c ->
 (10*Z.of_N (LpN p)<=Z.of_nat G)%Z ->
 exists W g, length W=S q /\ (Ew W=4*value q d+4)%Z /\
 Z.of_nat g=(Z.of_nat G-chargeChild p c)%Z /\
 forall l r, childAt p A t (G-c) l r -[tm]->+ afterReturn p l t W g r.
Proof.
 intros P V (X & h & b & L & Stop & _ & C & T & -> & F) H.
 destruct (saved _ _ _ _ _ _ _ _ Stop V T) as (W & Len & Val & Eq).
 pose proof (LpN_pos p). pose proof (KdU_bnd p ltac:(lia)) as K.
 assert (D:(Kd p<=Z.of_nat (G-c)-Uout p)%Z) by lia.
 exists W,(Z.to_nat (Z.of_nat G-chargeChild p c)). split;[exact Len|].
 split;[exact Val|]. split;[unfold chargeChild;lia|].
 intros l r.
 destruct (child_resume p l _ (3+t) (G-c) r P F D) as (g & E & Run).
 rewrite Eq,restore,all_train in Run.
 replace (S (p-1)) with p in Run by lia.
 replace (Z.to_nat (Z.of_nat G-chargeChild p c)) with g by
  (pose proof (LpN_pos p);unfold chargeChild;lia).
 unfold afterReturn,childAt. rewrite Eq. exact Run.
Qed.
