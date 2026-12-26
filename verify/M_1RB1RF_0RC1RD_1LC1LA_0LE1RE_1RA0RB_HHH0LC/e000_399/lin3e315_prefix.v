From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e40_lvg lin3e27_geo lin3e11_inv lin3e15_cross lin3e27_inv.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma retained_first d r st i :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 Firstd d r (firstn i (rsOf st)).
Proof.
 intros D A [R [H B]]. split;[exact R|]. split;[exact H|].
 pose proof (proj2 (proj2 (proj2 (proj1 A)))) as Y.
 change (Forall (fun a=>0<=vL (dlam d) (dkap d) a) (rsOf st)) in Y.
 destruct (rsOf st) as [|a t];[destruct i;exact B|].
 destruct i;[|exact B].
 pose proof (proj1 (proj2 D)) as L. apply (vL_aff _ L) in B.
 cbn [firstn]. rewrite B. apply Z.mul_nonneg_nonneg;[lia|exact (Forall_inv Y)].
Qed.
Lemma first_more (rs:list Z) i : (i<length rs)%nat ->
 firstn (S i) rs = firstn i rs ++ [nth i rs 0].
Proof.
 revert rs. induction i;intros [|x rs] H;try solve [cbn in H;lia].
 - reflexivity.
 - cbn [firstn nth app]. f_equal. apply IHi. cbn in H. lia.
Qed.
Definition prefix_gaps d st j := gapsOf (dP d) (firstn j (rsOf st)).
Theorem valid_prefix d st r j :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 (j<=length (rsOf st))%nat -> (forall i,(i<j)%nat -> roomR d r i) ->
 CrossG [dcl d] (dP d) r (prefix_gaps d st j).
Proof.
 intros D A R J C. destruct j as [|i];[exact I|].
 pose proof (proj1 A) as T.
 pose proof (TrGL_firstn _ _ _ _ _ _ (rsOf st) i T) as V.
 pose proof (retained_first d r st i D A R) as F.
 assert (Cap:capS (dlam d) (dkap d) (dM d) r (firstn i (rsOf st))).
 { unfold capS. rewrite firstn_length,Nat.min_l by lia. exact (C i (Nat.lt_succ_diag_r _)). }
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 D)))))) as Gap.
 set (y:=nth i (rsOf st) 0).
 assert (H:dlo d<=y<=dM d).
 { apply (proj1 (Forall_forall _ _) (proj1 (proj2 T))). exact (nth_In _ _ J). }
 pose proof (Gap y H) as G.
 unfold prefix_gaps. rewrite first_more by exact J. unfold gapsOf. rewrite map_app.
 exact (proj1 (crossG_core _ _ _ _ _ _ _ _ _ _ _ D _ r
   (Z.to_N (KR (dP d)+4-3*y)) V F Cap ltac:(clear -G;lia))).
Qed.
