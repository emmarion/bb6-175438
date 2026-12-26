(* lin3xs6_z_f10_first: lin3f10_first WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f10_first. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e708_shape lin3e709_body lin3e709_stage lin3f10_guard lin3xs6_z_f10_guard lin3f10_stage lin3xs6_z_f10_stage lin3e93_sweep.
From L3 Require Import lin3f10_first.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem child_word r k G n m o q s :
 rOK r -> 3<=k -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> snugR r k K1 1 q 2 s ->
 exists d,vobj s (view k o)=Some d /\ snugR r k KE 0 (q+length (core k o)+3) 1 d.
Proof.
 intros R0 K Q C D F.
 destruct (large_scale k K) as (P & A & B).
 destruct (emission_counts _ _ _ _ _ D) as ((L & H) & R & J & _).
 pose proof (small_cost (P0K k) (q+length (core k o)) ltac:(lia) ltac:(unfold ceiling in C;lia)) as V.
 unfold view. cbn [vobj].
 destruct (core_read_r r k G n m o K1 1 q s R0 K ltac:(discriminate) Q C D F) as (a & E & G1).
 rewrite E. replace (q+length (core k o)+3) with (3+(q+length (core k o))) by lia.
 replace (snugR r k KE 0 (3+(q+length (core k o))) 1) with
   (snugR r k KE 0 (3+(q+length (core k o))) (rN (lastG o))) by now rewrite R.
 apply (end_r r) with (k:=K1) (h:=1) (q:=q+length (core k o));try assumption;try discriminate;try lia;reflexivity.
Qed.
