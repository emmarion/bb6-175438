From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e707_cost lin3e707_token lin3e108_l1s lin3e707_train lin3e708_shape lin3e709_body lin3e709_stage.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3f10_guard lin3f10_train lin3f10_stage lin3f10_first lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition phaseM r k (f:bool) q :=
 if f then snugR r k KE 0 q 2 else snugR r k K1 1 q 2.
Definition leavingM r k (f:bool) q :=
 if f then snugR r k KV 0 q 1 else snugR r k KE 0 q 1.
Definition gainM (f:bool) := if f then 1 else 3.
Definition offM (f:bool) u := if Nat.even u then (if f then 0 else 2) else 1.
Lemma offM_step f u : 1<=u -> offM f (S u)+2=offM (negb f) u+gainM f.
Proof.
 unfold offM,gainM. rewrite Nat.even_succ. unfold Nat.odd.
 destruct f,(Nat.even u);cbn;lia.
Qed.
Theorem word_readM r k G n m o f q s :
 rOK r -> 3<=k -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> phaseM r k f q s ->
 exists d,vobj s (view k o)=Some d /\ leavingM r k f (q+length (core k o)+3) d.
Proof.
 intros R0 K Q C D F.
 destruct f;cbn [phaseM leavingM] in *.
 - destruct (large_scale k K) as (P & A & B).
   destruct (emission_counts _ _ _ _ _ D) as ((L & H) & R & J & _).
   pose proof (small_cost (P0K k) (q+length (core k o)) ltac:(lia) ltac:(unfold ceiling in C;lia)) as V.
   unfold view. cbn [vobj].
   destruct (core_read_r r k G n m o KE 0 q s R0 K ltac:(discriminate) Q C D F) as (a & E & G1).
   rewrite E. replace (q+length (core k o)+3) with (3+(q+length (core k o))) by lia.
   replace (snugR r k KV 0 (3+(q+length (core k o))) 1) with
     (snugR r k KV 0 (3+(q+length (core k o))) (rN (lastG o))) by now rewrite R.
   apply (end_r r) with (k:=KE) (h:=0) (q:=q+length (core k o));try assumption;try discriminate;try lia;reflexivity.
 - exact (child_word r k G n m o q s R0 K Q C D F).
Qed.
Lemma wait_trainM r k f q xs s :
 rOK r -> 3<=k -> 65<=q -> q+length xs+1<=ceiling k ->
 Forall (broad k) xs -> xs<>[] -> leavingM r k f q s ->
 exists d,vtrain s (xs++[L6K k])=Some d /\
 phaseM r k (negb f) (q+length xs+1-(if f then 2 else 0)) d.
Proof.
 intros R0 K Q C B N L. destruct (last_gap k K) as (D & R).
 destruct f;cbn [phaseM leavingM negb] in *.
 - destruct xs as [|x xs];[contradiction|].
   inversion B as [|? ? (U & V) T];subst.
   destruct (large_scale k K) as (A & P & H).
   pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold ceiling in C;lia)).
   destruct (unwrap_r r (p4 (PK k)) 0 q s x R0 ltac:(lia) ltac:(lia) L ltac:(lia) V) as (a & E & F).
   change (snugR r k K1 1 (q-1) (4+rN x mod 2) a) in F.
   cbn [app vtrain length] in C |- *. rewrite E.
   destruct (broad_train_r r k K1 1 _ _ R0 K ltac:(discriminate) T D (q-1) _ _ ltac:(lia) ltac:(lia) F) as (d & Y & Z).
   rewrite R in Z. replace (q+S (length xs)+1-2) with (q-1+length xs+1) by lia.
   exists d;auto.
 - destruct (broad_train_r r k KE 0 _ _ R0 K ltac:(discriminate) B D q _ _ ltac:(lia) C L) as (d & Y & Z).
   rewrite R in Z. rewrite Nat.sub_0_r. exists d;auto.
Qed.
Theorem whole_readM r k t m o f q s :
 rOK r -> 3<=k -> 64<=q -> q+PK k+3+(t-m)<=ceiling k ->
 m+3<=t -> emitted k (L6K k) t m o -> phaseM r k f q s ->
 exists a d,vobj s (view k o)=Some a /\ vtrain a (pending o)=Some d /\
 phaseM r k (negb f) (q+PK k+(t-m)+gainM f) d.
Proof.
 intros R0 K Q C M U F.
 destruct (word_readM r k _ _ _ o f q s R0 K Q ltac:(lia) U F) as (a & E & A).
 destruct (emission_counts _ _ _ _ _ U) as (_ & _ & L & I & xs & Y & B).
 rewrite Y,app_length in I. cbn [length] in I.
 assert (N:xs<>[]) by (intro W;rewrite W in I;cbn [length] in I;lia).
 destruct (wait_trainM r k f (q+length (core k o)+3) xs a R0 K ltac:(lia) ltac:(lia) B N A)
   as (d & V & D).
 exists a,d. rewrite Y. split;[exact E|]. split;[exact V|].
 replace (q+PK k+(t-m)+gainM f) with
   (q+length (core k o)+3+length xs+1-(if f then 2 else 0))
   by (unfold gainM;destruct f;lia). exact D.
Qed.
Inductive seriesW k G n : nat -> nat -> list obL -> Prop :=
| baseW m o : 1<=m -> m+1<=n -> emitted k G n m o ->
 seriesW k G n (m+1) 1 [o]
| extendW t u tail m o : seriesW k G n t u tail ->
 1<=m -> m+3<=t -> emitted k (L6K k) t m o ->
 seriesW k G n (m+1) (S u) (o::tail).
Lemma seriesW_bound k G n t u os :
 seriesW k G n t u os -> t<=n /\ 1<=u.
Proof. induction 1;lia. Qed.
