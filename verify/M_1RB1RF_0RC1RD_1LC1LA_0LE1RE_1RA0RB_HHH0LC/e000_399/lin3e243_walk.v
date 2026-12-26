From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3s3_ret lin3e9_unit lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e30_carry.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e230_enter.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem climb_walk P l Bs s m G r z X z' Rt :
 ge2 Bs -> (s<=2*LpN (S P))%N -> (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 AscV P (Z.of_N (bigToken s m)) r z X z' ->
 exists extra a Rr, ge2 extra /\ (2<=a)%N /\
 gapsR extra ([S0]^^(N.to_nat (a-2)) *> den Rr 0inf) =
   [S0]^^(N.to_nat (X-2)) *> denZ P z' Rt /\
 upAt P (ls l (btoks Bs)) s m G (denZ P z Rt) -[tm]->+ Walk l (extra++Bs) a Rr.
Proof.
 intros B T E A.
 destruct (A s m G T eq_refl ltac:(lia) Rt Bs) as
  (Gs & R1 & Xs & s1 & m1 & Ge & extra & a & Rr & Z0 & (H & _ & C) & Q & D).
 assert (J:ge2 (Xs++Bs)) by (apply Forall_app;auto).
 destruct (end_run l _ _ _ _ _ _ _ _ _ Q J) as (Run & F & Y).
 unfold ge2 in F. apply Forall_app in F.
 exists extra,a,Rr. split;[exact (proj1 F)|]. split;[exact Y|]. split;[exact D|].
 unfold upAt,denZ. rewrite Z0,trailRuns_den.
 unfold Arr in Run. rewrite btoks_app,ls_app3 in Run.
 exact (evstep_progress_trans _ _ _ _ (C _ _) Run).
Qed.
