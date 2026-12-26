From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e707_guard lin3e707_cost lin3e17_val lin3e707_token lin3e707_train lin3e708_shape lin3e331_unit lin3e51_sweepv lin3e709_body lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition phase k (f:bool) q :=
 if f then snug k KE 1 q 2 else snug k K1 0 q 2.
Definition leaving k (f:bool) q :=
 if f then snug k KV 1 q 1 else snug k KE 1 q 1.
Definition tip (f:bool) := if f then 3 else 2.
Definition view k o := OA (core k o) (lastG o).
Lemma core_read k G n m o j h q s :
 3<=k -> j<>KV -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> snug k j h q 2 s ->
 exists d,vtrain s (core k o)=Some d /\ snug k j h (q+length (core k o)) 2 d.
Proof.
 intros K J Q C D F. destruct D as [g xs A B X Y|p t g xs L T A B X Y].
 - cbn [core]. rewrite dtsN_length. exact (units_read k j h _ K J (le_n _) _ _ Q F).
 - cbn [core]. rewrite app_length,dtsN_length.
   assert (H:length (fast_lean p (PK k-p-1) t)=PK k-p-1+2).
   { unfold fast_lean. rewrite app_length,length_map,length_rev,length_seq. reflexivity. }
   rewrite H. replace (q+(PK k-p-1+2+p)) with (q+PK k+1) by lia.
   exact (lean_read _ _ _ _ _ _ _ K J Q C L T F).
Qed.
Lemma emission_counts k G n m o :
 emitted k G n m o ->
 broad k (lastG o) /\ rN (lastG o)=1 /\
 PK k<=length (core k o)<=PK k+1 /\
 length (core k o)+length (pending o)+m=PK k+n /\
 exists xs, pending o=xs++[G] /\ Forall (broad k) xs.
Proof.
 destruct 1 as [g xs A B X Y|p t g xs L T A B X Y];cbn [core lastG pending];
 rewrite ?app_length,?dtsN_length;try (unfold fast_lean;rewrite app_length,length_map,length_rev,length_seq);
 cbn [length];split;[exact A| |exact A|];split;[exact B| |exact B|];split;[lia| |lia|];
 split;[lia| |lia|];exists xs;auto.
Qed.
Theorem word_read k G n m o f q s :
 3<=k -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> phase k f q s ->
 exists d,vobj s (view k o)=Some d /\ leaving k f (q+length (core k o)+tip f) d.
Proof.
 intros K Q C D F.
 destruct (large_scale k K) as (P & A & B).
 destruct (emission_counts _ _ _ _ _ D) as ((L & H) & R & J & _).
 pose proof (small_cost (P0K k) (q+length (core k o)) ltac:(lia) ltac:(unfold ceiling in C;lia)) as V.
 unfold view. cbn [vobj]. destruct f;cbn [phase leaving tip] in *.
 - destruct (core_read k G n m o KE 1 q s K ltac:(discriminate) Q C D F) as (a & E & G1).
   rewrite E. replace (q+length (core k o)+3) with (3+(q+length (core k o))) by lia.
   replace (snug k KV 1 (3+(q+length (core k o))) 1) with (snug k KV 1 (3+(q+length (core k o))) (rN (lastG o))) by now rewrite R.
   apply safe_end with (k:=KE) (h:=1) (q:=q+length (core k o));try assumption;try discriminate;try lia;reflexivity.
 - destruct (core_read k G n m o K1 0 q s K ltac:(discriminate) Q C D F) as (a & E & G1).
   rewrite E. replace (q+length (core k o)+2) with (2+(q+length (core k o))) by lia.
   replace (snug k KE 1 (2+(q+length (core k o))) 1) with
     (snug k KE 1 (2+(q+length (core k o))) (rN (lastG o))) by now rewrite R.
   apply safe_end with (k:=K1) (h:=0) (q:=q+length (core k o));try assumption;try discriminate;try lia;reflexivity.
Qed.
