From BusyCoq Require BB62 Helper TM.
From L3 Require lin3s6_kd.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3s3_fdesc lin3e230_enter.
Import ListNotations.
From L3 Require Import lin3e632_cut.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_window lin3d27_death.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e9_unit lin3e194_child lin3e12_place lin3e227_upper lin3e188_resume lin3c3_marker lin3d25_train.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL spent.
Definition planted P x (l:side) r :=
 l {{C}}> [S1] *> [S0]^^(6*Lp P+2) *> trainR (dtr P)
    (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(Z.to_nat (x-tollL P)) *> r).
Definition action P x l r :=
 if (tollL P<=?x)%Z then planted P x l r
 else if (spent P<=?x)%Z then spill P l (newCount P) (Z.to_nat (x-spent P)) r
 else rowStop P x l r.
Local Transparent tollL spent.
Lemma placement P x s G :
 (s<=2*LpN (S P))%N -> (0<=x)%Z ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=x)%Z ->
 placeB P s G=if (tollL P<=?x)%Z then Some (Z.to_N (x-tollL P)) else None.
Proof.
 intros H X E. unfold placeB.
 rewrite (proj2 (N.leb_le _ _) H),(proj2 (N.leb_le (bOf (S P) s) G) ltac:(lia)).
 replace (Z.of_N (G-bOf (S P) s)-lin3d25_window.UoN P-lin3s6_kd.KdC P)%Z
   with (x-tollL P)%Z by (unfold tollL;lia).
 cbn [andb]. destruct (Z.leb_spec 0 (x-tollL P));destruct (Z.leb_spec (tollL P) x);try lia;reflexivity.
Qed.
Theorem choose P x l s n G r :
 2<=P -> (0<=x)%Z -> (s<=2*LpN (S P))%N ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=x)%Z ->
 let t:=ls l [2;6+3*N.to_nat s+N.to_nat n] in
 stopSpec P x /\ upAt P l s n G r -[tm]->* action P x t r.
Proof.
 intros A X H E t. destruct (full_countdown P x l s n G r ltac:(lia) X H E) as [Y Run].
 split;[exact Y|]. unfold action. pose proof (placement _ _ _ _ H X E) as Pay.
 destruct (Z.leb_spec (tollL P) x).
 - unfold planted. replace (Z.to_nat (x-tollL P)) with (N.to_nat (Z.to_N (x-tollL P))) by lia.
   exact (progress_evstep _ _ _ (e12_placeB P s n G _ l r ltac:(lia) Pay)).
 - destruct (Z.leb_spec (spent P) x);[|exact Run].
   pose proof (flevel_bOf (S P) s G ltac:(lia) ltac:(lia)) as F.
   pose proof (proj2 (flevel_spec (S P) t1 s G _ l (N.to_nat n) r
     (or_intror eq_refl) ltac:(lia) H F)) as M.
   replace (S P-1) with P in M by lia. rewrite <-fresh_ok in M.
   refine (evstep_trans _ _ _ _ M (progress_evstep _ _ _ (child_countdown P t _ r _ A _))).
   change (lin3d25_window.UoN P) with (spent P). unfold spent in *. lia.
Qed.
