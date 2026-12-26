(* lin3xs6_z_i05_turn: lin3i05_turn WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i05_turn. *)
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep lin3e105_skel lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3i05_turn.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem turn_v r X h q s g :
 rOK r -> 64<=X -> (64<=q)%nat -> margin r X KV h q 3 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\ margin r X KE h q (rN g) d.
Proof.
 intros R0 A Q F L U.
 destruct (bounds_r _ _ _ _ _ _ _ R0 A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 assert (J:bres I=3%nat) by (unfold bokP in R;lia).
 destruct (vmk_mgR KV Hd q I g m ltac:(lia) M B
    ltac:(rewrite J;exact L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|reflexivity].
 - eexists. split;[exact H|].
   rewrite J in D |- *. change (2*zl d=2*zl (KV,Hd,q,I)) in D.
   change (lin3xs6_rel.dn r*zl (KV,Hd,q,I)<=lin3xs6_rel.nu r*(m-256*X)) in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m-Z.of_N g-17-32*X)).
   destruct R0 as (R0 & _). lin3xs6_rel.resc.
Qed.
Local Open Scope nat_scope.
