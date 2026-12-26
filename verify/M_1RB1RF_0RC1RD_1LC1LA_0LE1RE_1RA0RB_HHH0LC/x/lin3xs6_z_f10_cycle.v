(* lin3xs6_z_f10_cycle: lin3f10_cycle WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f10_cycle. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e707_cost lin3e707_token lin3e707_train lin3e708_shape lin3e709_body lin3e709_stage lin3f10_guard lin3xs6_z_f10_guard lin3f10_train lin3xs6_z_f10_train lin3f10_stage lin3xs6_z_f10_stage lin3e93_sweep.
From L3 Require Import lin3f10_cycle.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wait_train_r r k f q xs s :
 rOK r -> 3<=k -> 64<=q -> q+length xs+1<=ceiling k ->
 Forall (broad k) xs -> xs<>[] -> leaving_r r k f q s ->
 exists d,vtrain s (xs++[L6K k])=Some d /\
 phase_r r k (negb f) (q+length xs+1-(if f then 1 else 0)) d.
Proof.
 intros R0 K Q C B N L. destruct (last_gap k K) as (D & R).
 destruct f;cbn [phase_r leaving_r negb] in *.
 - destruct xs as [|x xs];[contradiction|].
   inversion B as [|? ? (U & V) T];subst.
   destruct (large_scale k K) as (A & P & H).
   pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold ceiling in C;lia)).
   destruct (unwrap_r r (p4 (PK k)) 1 q s x R0 ltac:(lia) Q L ltac:(lia) V) as (a & E & F).
   change (snugR r k K1 0 q (4+rN x mod 2) a) in F.
   cbn [app vtrain length] in C |- *. rewrite E.
   destruct (broad_train_r r k K1 0 _ _ R0 K ltac:(discriminate) T D q _ _ Q ltac:(lia) F) as (d & Y & Z).
   rewrite R in Z. replace (q+S (length xs)+1-1) with (q+length xs+1) by lia.
   exists d;auto.
 - destruct (broad_train_r r k KE 1 _ _ R0 K ltac:(discriminate) B D q _ _ Q C L) as (d & Y & Z).
   rewrite R in Z. rewrite Nat.sub_0_r. exists d;auto.
Qed.
Theorem whole_read_r r k t m o f q s :
 rOK r -> 3<=k -> 64<=q -> q+PK k+3+(t-m)<=ceiling k ->
 m+3<=t -> emitted k (L6K k) t m o -> phase_r r k f q s ->
 exists a d,vobj s (view k o)=Some a /\ vtrain a (pending o)=Some d /\
 phase_r r k (negb f) (q+PK k+2+(t-m)) d.
Proof.
 intros R0 K Q C M U F.
 destruct (word_read_r r k _ _ _ o f q s R0 K Q ltac:(lia) U F) as (a & E & A).
 destruct (emission_counts _ _ _ _ _ U) as (_ & _ & L & I & xs & Y & B).
 rewrite Y,app_length in I. cbn [length] in I.
 assert (J:2<=tip f<=3) by (unfold tip;destruct f;lia).
 assert (N:xs<>[]) by (intro W;rewrite W in I;cbn [length] in I;lia).
 destruct (wait_train_r r k f (q+length (core k o)+tip f) xs a R0 K ltac:(lia) ltac:(lia) B N A)
   as (d & V & D).
 exists a,d. rewrite Y. split;[exact E|]. split;[exact V|].
 replace (q+PK k+2+(t-m)) with
   (q+length (core k o)+tip f+length xs+1-(if f then 1 else 0))
   by (unfold tip;destruct f;lia). exact D.
Qed.
