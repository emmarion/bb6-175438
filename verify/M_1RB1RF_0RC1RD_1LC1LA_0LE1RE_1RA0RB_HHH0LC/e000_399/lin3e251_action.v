From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e12_place lin3e20_asc lin3e20_zone lin3e30_carry.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e243_walk lin3e38_sz lin3e230_enter lin3e245_fire lin3e223_place lin3e12_ret lin3e251_deposit lin3e9_ret lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition accepts4 ka s m G R R' :=
 forall l Bs, ge2 Bs ->
 exists extra a T, ge2 extra /\ (2<=a)%N /\
 gapsR extra ([S0]^^(N.to_nat (a-2)) *> den T 0inf) =
   [S0]^^(N.to_nat (bigToken s m-2)) *> den R' 0inf /\
 upAt (front4 ka) (ls l (btoks Bs)) s m G (den R 0inf) -[tm]->+
 Walk l (extra++Bs) a T.
Lemma upper_action ka s m G r z z' Rt :
 (s<=2*LpN (fourthSize ka))%N ->
 (Z.of_N G-Z.of_N (bOf (fourthSize ka) s)=r)%Z ->
 AscV (front4 ka) (Z.of_N (bigToken s m)) r z (bigToken s m) z' ->
 accepts4 ka s m G (runsZ (front4 ka) z Rt) (runsZ (front4 ka) z' Rt).
Proof.
 intros H E A l Bs B. exact (climb_walk (front4 ka) l Bs s m G r z _ z' Rt B H E A).
Qed.
Definition stored4 ka h Rt :=
 let P:=front4 ka in
 runsZ P [([(N.of_nat (6*Lp P+2)-2)%N],Some (N.of_nat h),None)] Rt.
Lemma place4 ka s m G e Rt :
 let P:=front4 ka in
 3<=ka -> (s<=2*LpN (fourthSize ka))%N ->
 P+5<=e -> (p4 e<=2*Z.of_N G)%Z ->
 exists h, (p4 e<=3*Z.of_nat h)%Z /\
 (Z.of_nat h=Z.of_N G-upperCost P s)%Z /\
 accepts4 ka s m G Rt (stored4 ka h Rt).
Proof.
 intros P K H D L.
 assert (Reg:RegSz P) by exact (proj2 (proj2 (regA_PL ka 2 K))).
 destruct (enough_upper P s (N.to_nat G) e Reg H D ltac:(lia)) as (M & J & A).
 rewrite N2Nat.id in A.
 eexists. split;[exact M|]. split;[lia|].
 intros l Bs B.
 destruct (end_run l _ _ _ _ _ _ _ _ _
   (End_place Bs P s m G _ Rt ltac:(pose proof (proj1 Reg);lia) A) B)
   as (Run & Ge & R).
 exists [bigToken s m],(N.of_nat (6*Lp P+2)),(trRuns (dtr P) (endRuns (N.of_nat (gapUpper P s (N.to_nat G))) Rt)).
 split;[constructor;[unfold bigToken;lia|constructor]|].
 exact (conj R (conj eq_refl Run)).
Qed.
