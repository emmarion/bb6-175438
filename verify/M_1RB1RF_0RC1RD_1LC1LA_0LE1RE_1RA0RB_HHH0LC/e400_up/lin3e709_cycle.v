From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e707_guard lin3e707_cost lin3e707_token lin3e707_train lin3e708_shape lin3e709_body lin3e709_stage lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wait_train k f q xs s :
 3<=k -> 64<=q -> q+length xs+1<=ceiling k ->
 Forall (broad k) xs -> xs<>[] -> leaving k f q s ->
 exists d,vtrain s (xs++[L6K k])=Some d /\
 phase k (negb f) (q+length xs+1-(if f then 1 else 0)) d.
Proof.
 intros K Q C B N L. destruct (last_gap k K) as (D & R).
 destruct f;cbn [phase leaving negb] in *.
 - destruct xs as [|x xs];[contradiction|].
   inversion B as [|? ? (U & V) T];subst.
   destruct (large_scale k K) as (A & P & H).
   pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold ceiling in C;lia)).
   destruct (safe_unwrap (p4 (PK k)) 1 q s x ltac:(lia) Q L ltac:(lia) V) as (a & E & F).
   change (snug k K1 0 q (4+rN x mod 2) a) in F.
   cbn [app vtrain length] in C |- *. rewrite E.
   destruct (broad_train k K1 0 _ _ K ltac:(discriminate) T D q _ _ Q ltac:(lia) F) as (d & Y & Z).
   rewrite R in Z. replace (q+S (length xs)+1-1) with (q+length xs+1) by lia.
   exists d;auto.
 - destruct (broad_train k KE 1 _ _ K ltac:(discriminate) B D q _ _ Q C L) as (d & Y & Z).
   rewrite R in Z. rewrite Nat.sub_0_r. exists d;auto.
Qed.
Theorem whole_read k t m o f q s :
 3<=k -> 64<=q -> q+PK k+3+(t-m)<=ceiling k ->
 m+3<=t -> emitted k (L6K k) t m o -> phase k f q s ->
 exists a d,vobj s (view k o)=Some a /\ vtrain a (pending o)=Some d /\
 phase k (negb f) (q+PK k+2+(t-m)) d.
Proof.
 intros K Q C M U F.
 destruct (word_read k _ _ _ o f q s K Q ltac:(lia) U F) as (a & E & A).
 destruct (emission_counts _ _ _ _ _ U) as (_ & _ & L & I & xs & Y & B).
 rewrite Y,app_length in I. cbn [length] in I.
 assert (J:2<=tip f<=3) by (unfold tip;destruct f;lia).
 assert (N:xs<>[]) by (intro W;rewrite W in I;cbn [length] in I;lia).
 destruct (wait_train k f (q+length (core k o)+tip f) xs a K ltac:(lia) ltac:(lia) B N A)
   as (d & V & D).
 exists a,d. rewrite Y. split;[exact E|]. split;[exact V|].
 replace (q+PK k+2+(t-m)) with
   (q+length (core k o)+tip f+length xs+1-(if f then 1 else 0))
   by (unfold tip;destruct f;lia). exact D.
Qed.
