From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cushion k : Z := if isV k then 2048 else 256.
Definition safeFold X k h q b s :=
 fits s (k,h,q,b) /\ exists m, Mg s m /\ zl s + cushion k*X <= 8*m.
Lemma safe_start X q b s :
 fitsT s ((K1,0%nat,q,b),1000000000) -> p4 q=256*X -> 0<=X ->
 safeFold X K1 0 q b s.
Proof.
 intros (F & m & H & D) E P. split;[exact F|]. exists m. split;[exact H|].
 rewrite (zl_fits _ _ F) in D |- *. unfold UU in D. change (2^32) with 4294967296 in D.
 change (1000000000*(2*p4 q)<=4294967296*m) in D.
 change (2*p4 q+256*X<=8*m). lia.
Qed.
Lemma safe_bound X k h q b s :
 64<=X -> (64<=q)%nat -> safeFold X k h q b s ->
 exists m,Mg s m /\ BQ q<=m /\ zl s + cushion k*X <= 8*m.
Proof.
 intros A Q (F & m & M & B). exists m. split;[exact M|]. split;[|exact B].
 rewrite (zl_fits _ _ F) in B.
 pose proof (zlK_ge (k,h,q,b)) as R. cbn [qK] in R.
 pose proof (BQ_UU q Q) as V. unfold UU in V. change (2^32) with 4294967296 in V.
 pose proof (BQ_nn q). unfold cushion in B. destruct (isV k);lia.
Qed.
Theorem safe_marker X k h q b s g :
 64<=X -> (64<=q)%nat -> k<>KV -> safeFold X k h q b s ->
 mkGc k b q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\ safeFold X k h (S q) (rN g) d.
Proof.
 intros A Q K F L U.
 destruct (safe_bound _ _ _ _ _ _ A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 destruct (vmk_mgR k Hd q I g m ltac:(lia) M B
    (Z.le_trans _ _ _ (mkGc_ok k b _ q R) L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|]. destruct k;[reflexivity|reflexivity|contradiction].
 - eexists. split;[exact H|].
   unfold mkR,mkM,cushion in *. destruct k;[| |contradiction];cbn [isV] in *;lia.
Qed.
Theorem safe_unwrap X h q s g :
 64<=X -> (64<=q)%nat -> safeFold X KV h q 1 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\
 safeFold X K1 (flipH h) (if Nat.eqb h 1 then q else q-1)%nat (4+rN g mod 2) d.
Proof.
 intros A Q F L U.
 destruct (safe_bound _ _ _ _ _ _ A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 assert (J:bres I=1%nat) by (unfold bokP in R;lia).
 destruct (vmk_mgR KV Hd q I g m ltac:(lia) M B
    ltac:(rewrite J;exact L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|reflexivity].
 - eexists. split;[exact H|].
   rewrite J in D |- *. change (2*zl d=1*zl (KV,Hd,q,I)) in D.
   change (zl (KV,Hd,q,I)+2048*X<=8*m) in C.
   change (zl d+256*X<=8*(m/2-Z.of_N g-4)). lia.
Qed.
Theorem safe_end X k h q s g k' h' q' :
 64<=X -> (64<=q)%nat -> k<>KV -> safeFold X k h q 2 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 kend (k,h,q,2%nat) true (rN g)=Some (k',h',q',rN g) ->
 exists d,vend s true g=Some d /\ safeFold X k' h' q' (rN g) d.
Proof.
 intros A Q K F L U T.
 destruct (safe_bound _ _ _ _ _ _ A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 destruct (vend_mg k Hd q I true g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ T R)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vend_sk;[exact E|exact F|exact T].
 - eexists. split;[exact H|]. unfold endM,endR,cushion in *.
   destruct k;[| |contradiction];cbn [isV] in *;destruct (isV k');lia.
Qed.
