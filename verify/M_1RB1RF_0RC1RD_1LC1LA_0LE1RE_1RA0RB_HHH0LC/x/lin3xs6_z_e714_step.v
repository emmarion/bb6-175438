(* lin3xs6_z_e714_step: lin3e714_step WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e714_step. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3e714_step.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem bank_marker r X k h q b s g :
 1<=r -> BQ q<=X -> 64<=X -> (64<=q)%nat -> k<>KV -> margin r X k h q b s ->
 mkGc k b q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\ margin r X k h (S q) (rN g) d.
Proof.
 intros R0 Q0 A Q K F L U.
 destruct (bounds _ _ _ _ _ _ _ R0 A Q0 F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 destruct (vmk_mgR k Hd q I g m ltac:(lia) M B
    (Z.le_trans _ _ _ (mkGc_ok k b _ q R) L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|]. destruct k;[reflexivity|reflexivity|contradiction].
 - eexists. split;[exact H|].
   unfold mkR,mkM,keep in *. destruct k;[| |contradiction];cbn [isV] in *;
    exact (lin3xs6_rel.marker_marginF _ _ _ _ _ _ R0 A U D C).
Qed.
Theorem bank_end r X k h q s g k' h' q' :
 1<=r -> BQ q<=X -> 64<=X -> (64<=q)%nat -> k<>KV -> margin r X k h q 2 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 kend (k,h,q,2%nat) true (rN g)=Some (k',h',q',rN g) ->
 exists d,vend s true g=Some d /\ margin r X k' h' q' (rN g) d.
Proof.
 intros R0 Q0 A Q K F L U T.
 destruct (bounds _ _ _ _ _ _ _ R0 A Q0 F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 destruct (vend_mg k Hd q I true g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ T R)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vend_sk;[exact E|exact F|exact T].
 - eexists. split;[exact H|].
   assert (T1:keep k' X<=256*X) by (unfold keep;destruct (isV k');lia).
   unfold endM,endR in *. unfold keep in C.
   destruct k;[| |contradiction];cbn [isV] in *;
    [exact (lin3xs6_rel.end_marginF _ _ _ _ _ _ 64 _ R0 A U T1 ltac:(lia) D C)|
     exact (lin3xs6_rel.end_marginF _ _ _ _ _ _ 32 _ R0 A U T1 ltac:(lia) D C)].
Qed.
