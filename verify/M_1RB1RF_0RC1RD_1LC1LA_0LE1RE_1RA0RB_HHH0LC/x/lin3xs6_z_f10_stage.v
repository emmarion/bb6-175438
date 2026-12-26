(* lin3xs6_z_f10_stage: lin3f10_stage WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f10_stage. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e707_cost lin3e17_val lin3e707_token lin3e707_train lin3e708_shape lin3e331_unit lin3e709_body lin3e709_stage lin3f10_guard lin3xs6_z_f10_guard lin3f10_train lin3xs6_z_f10_train lin3f10_body lin3xs6_z_f10_body lin3e93_sweep.
From L3 Require Import lin3f10_stage.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition phase_r r k (f:bool) q :=
 if f then snugR r k KE 1 q 2 else snugR r k K1 0 q 2.
Definition leaving_r r k (f:bool) q :=
 if f then snugR r k KV 1 q 1 else snugR r k KE 1 q 1.
Lemma core_read_r r k G n m o j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> snugR r k j h q 2 s ->
 exists d,vtrain s (core k o)=Some d /\ snugR r k j h (q+length (core k o)) 2 d.
Proof.
 intros R0 K J Q C D F. destruct D as [g xs A B X Y|p t g xs L T A B X Y].
 - cbn [core]. rewrite dtsN_length. exact (units_read_r r k j h _ R0 K J (le_n _) _ _ Q F).
 - cbn [core]. rewrite app_length,dtsN_length.
   assert (H:length (fast_lean p (PK k-p-1) t)=PK k-p-1+2).
   { unfold fast_lean. rewrite app_length,length_map,length_rev,length_seq. reflexivity. }
   rewrite H. replace (q+(PK k-p-1+2+p)) with (q+PK k+1) by lia.
   exact (lean_read_r r _ _ _ _ _ _ _ R0 K J Q C L T F).
Qed.
Theorem word_read_r r k G n m o f q s :
 rOK r -> 3<=k -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> phase_r r k f q s ->
 exists d,vobj s (view k o)=Some d /\ leaving_r r k f (q+length (core k o)+tip f) d.
Proof.
 intros R0 K Q C D F.
 destruct (large_scale k K) as (P & A & B).
 destruct (emission_counts _ _ _ _ _ D) as ((L & H) & R & J & _).
 pose proof (small_cost (P0K k) (q+length (core k o)) ltac:(lia) ltac:(unfold ceiling in C;lia)) as V.
 unfold view. cbn [vobj]. destruct f;cbn [phase_r leaving_r tip] in *.
 - destruct (core_read_r r k G n m o KE 1 q s R0 K ltac:(discriminate) Q C D F) as (a & E & G1).
   rewrite E. replace (q+length (core k o)+3) with (3+(q+length (core k o))) by lia.
   replace (snugR r k KV 1 (3+(q+length (core k o))) 1) with (snugR r k KV 1 (3+(q+length (core k o))) (rN (lastG o))) by now rewrite R.
   apply (end_r r) with (k:=KE) (h:=1) (q:=q+length (core k o));try assumption;try discriminate;try lia;reflexivity.
 - destruct (core_read_r r k G n m o K1 0 q s R0 K ltac:(discriminate) Q C D F) as (a & E & G1).
   rewrite E. replace (q+length (core k o)+2) with (2+(q+length (core k o))) by lia.
   replace (snugR r k KE 1 (2+(q+length (core k o))) 1) with
     (snugR r k KE 1 (2+(q+length (core k o))) (rN (lastG o))) by now rewrite R.
   apply (end_r r) with (k:=K1) (h:=0) (q:=q+length (core k o));try assumption;try discriminate;try lia;reflexivity.
Qed.
