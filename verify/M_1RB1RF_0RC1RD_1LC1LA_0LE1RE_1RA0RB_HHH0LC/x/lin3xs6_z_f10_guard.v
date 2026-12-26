(* lin3xs6_z_f10_guard: lin3f10_guard WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f10_guard. *)
From L3 Require lin3e111_conv.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f10_guard.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rOK r := 1<=r<=r.
Lemma bounds_r r X k h q b s :
 rOK r -> 64<=X -> (64<=q)%nat -> margin r X k h q b s ->
 exists m,Mg s m /\ BQ q<=m /\ lin3xs6_rel.dn r*zl s<=lin3xs6_rel.nu r*(m-keep k X).
Proof. intros (R0 & _). exact (lin3xs6_rel.boundsF r X k h q b s R0). Qed.
Theorem marker_r r X k h q b s g :
 rOK r -> 64<=X -> (64<=q)%nat -> k<>KV -> margin r X k h q b s ->
 mkGc k b q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\ margin r X k h (S q) (rN g) d.
Proof.
 intros R0 A Q K F L U.
 destruct (bounds_r _ _ _ _ _ _ _ R0 A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 destruct (vmk_mgR k Hd q I g m ltac:(lia) M B
    (Z.le_trans _ _ _ (mkGc_ok k b _ q R) L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|]. destruct k;[reflexivity|reflexivity|contradiction].
 - eexists. split;[exact H|].
   unfold mkR,mkM,keep in *. destruct k;[| |contradiction];cbn [isV] in *;
    exact (lin3xs6_rel.marker_marginF _ _ _ _ _ _ (proj1 R0) A U D C).
Qed.
Theorem end_r r X k h q s g k' h' q' :
 rOK r -> 64<=X -> (64<=q)%nat -> k<>KV -> margin r X k h q 2 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 kend (k,h,q,2%nat) true (rN g)=Some (k',h',q',rN g) ->
 exists d,vend s true g=Some d /\ margin r X k' h' q' (rN g) d.
Proof.
 intros R0 A Q K F L U T.
 destruct (bounds_r _ _ _ _ _ _ _ R0 A Q F) as (m & M & B & C).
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
    [exact (lin3xs6_rel.end_marginF _ _ _ _ _ _ 64 _ (proj1 R0) A U T1 ltac:(lia) D C)|
     exact (lin3xs6_rel.end_marginF _ _ _ _ _ _ 32 _ (proj1 R0) A U T1 ltac:(lia) D C)].
Qed.
Theorem unwrap_r r X h q s g :
 rOK r -> 64<=X -> (64<=q)%nat -> margin r X KV h q 1 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\
 margin r X K1 (flipH h) (if Nat.eqb h 1 then q else q-1)%nat (4+rN g mod 2) d.
Proof.
 intros R0 A Q F L U.
 destruct (bounds_r _ _ _ _ _ _ _ R0 A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 assert (J:bres I=1%nat) by (unfold bokP in R;lia).
 destruct (vmk_mgR KV Hd q I g m ltac:(lia) M B
    ltac:(rewrite J;exact L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|reflexivity].
 - eexists. split;[exact H|].
   rewrite J in D |- *. change (2*zl d=1*zl (KV,Hd,q,I)) in D.
   change (lin3xs6_rel.dn r*zl (KV,Hd,q,I)<=lin3xs6_rel.nu r*(m-256*X)) in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m/2-Z.of_N g-4-32*X)).
   destruct R0 as (R0 & _). lin3xs6_rel.resc.
Qed.
Definition snugR r k := margin r (p4 (PK k)).
Lemma snug_r k j h q b s : snug k j h q b s -> snugR 8 k j h q b s.
Proof. apply margin_start. Qed.
Lemma snugR_mono r r' k j h q b s :
 1<=r<=r' -> snugR r k j h q b s -> snugR r' k j h q b s.
Proof. exact (lin3xs6_rel.marginF_mono r r' (p4 (PK k)) j h q b s). Qed.
