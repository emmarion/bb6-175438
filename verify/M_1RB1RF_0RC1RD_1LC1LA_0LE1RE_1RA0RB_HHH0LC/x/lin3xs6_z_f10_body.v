(* lin3xs6_z_f10_body: lin3f10_body WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f10_body. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e111_int.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e35_kap lin3e17_val lin3e707_token lin3e707_train lin3e331_unit lin3e709_body lin3f10_guard lin3xs6_z_f10_guard lin3f10_train lin3xs6_z_f10_train lin3e93_sweep.
From L3 Require Import lin3f10_body.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma six_series_r r k p j h js :
 rOK r -> 3<=k -> j<>KV -> Forall (fun i=>p+i<=PK k) js ->
 forall q s,64<=q -> snugR r k j h q 2 s ->
 exists d,vtrain s (map (fun i=>(6*LpF (p+i))%N) js)=Some d /\
 snugR r k j h (q+length js) 2 d.
Proof.
 intros R0 K J A. induction A as [|i js I F IH];intros q s Q H.
 - cbn [length]. rewrite Nat.add_0_r. exists s. auto.
 - destruct (six_read_r r k j h q s _ R0 K Q J H I) as (a & E & B).
   cbn [length map vtrain]. rewrite E. replace (q+S (length js)) with (S q+length js) by lia.
   exact (IH (S q) _ ltac:(lia) B).
Qed.
Lemma lean_read_r r k p t j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+PK k+1<=ceiling k ->
 P0K k<=p<PK k -> broad k (t-2)%N -> snugR r k j h q 2 s ->
 exists d,vtrain s (fast_lean p (PK k-p-1) t++dtsN p)=Some d /\ snugR r k j h (q+PK k+1) 2 d.
Proof.
 intros R0 K J Q C P W F.
 set (js:=rev (seq 1 (PK k-p-1))).
 assert (L:length js=PK k-p-1) by (unfold js;rewrite length_rev,length_seq;reflexivity).
 assert (I:Forall (fun i=>p+i<=PK k) js).
 { apply Forall_forall. unfold js. intros i A. rewrite <-in_rev in A. apply in_seq in A. lia. }
 destruct (six_series_r r k p j h _ R0 K J I q s Q F) as (a & E & B).
 destruct (broad_train_r r k j h [(t-2)%N] _ R0 K J ltac:(constructor;[exact W|constructor])
   (inner_gap k p P) (q+length js) 2 a ltac:(lia) ltac:(cbn [length];lia) B)
   as (b & R & D).
 rewrite six_res in D. cbn [length] in D.
 destruct (units_read_r r k j h p R0 K J ltac:(lia) (q+length js+1+1) b ltac:(lia) D) as (d & V & T).
 exists d. split.
 - unfold fast_lean. fold js. rewrite vtrain_app,vtrain_app,E.
   cbn [app] in R. rewrite R. exact V.
 - replace (q+PK k+1) with (q+length js+1+1+p) by lia. exact T.
Qed.
