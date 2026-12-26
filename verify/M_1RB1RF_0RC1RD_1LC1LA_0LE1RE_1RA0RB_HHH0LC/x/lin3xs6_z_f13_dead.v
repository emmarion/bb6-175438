(* lin3xs6_z_f13_dead: lin3f13_dead WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f13_dead. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e111_int lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e35_kap lin3e108_l1s.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3f01_enter lin3e709_render lin3e707_train lin3e707_token lin3f10_guard lin3xs6_z_f10_guard lin3f10_train lin3xs6_z_f10_train lin3e93_sweep.
From L3 Require Import lin3f13_dead.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma six_any r k j h q c s p :
 rOK r -> 3<=k -> 64<=q -> j<>KV -> (c=2 \/ c=4) -> snugR r k j h q c s -> p<=PK k ->
 exists d,vmk s (6*LpF p)%N=Some d /\ snugR r k j h (S q) 2 d.
Proof.
 intros R0 K Q J Cc F P.
 pose proof (large_scale k K). destruct (six_bound _ _ P) as (L & U).
 assert (G:(mkGc j c q<=Z.of_N (6*LpF p))%Z).
 { destruct Cc;subst c;(destruct j;[exact (N2Z.is_nonneg _)|exact L|contradiction]). }
 pose proof (marker_r r (p4 (PK k)) j h q c s (6*LpF p)%N R0 ltac:(lia) Q J F G U) as V.
 rewrite six_res in V. exact V.
Qed.
Lemma units_any r k j h q c s p :
 rOK r -> 3<=k -> j<>KV -> 1<=p<=PK k -> 64<=q -> (c=2 \/ c=4) -> snugR r k j h q c s ->
 exists d,vtrain s (dtsN p)=Some d /\ snugR r k j h (q+p) 2 d.
Proof.
 intros R0 K J P Q Cc F. destruct p as [|p];[lia|].
 destruct (six_any r k j h q c s p R0 K Q J Cc F ltac:(lia)) as (u & E & U).
 cbn [dtsN vtrain]. rewrite E. replace (q+S p) with (S q+p) by lia.
 exact (units_read_r r k j h p R0 K J ltac:(lia) (S q) u ltac:(lia) U).
Qed.
