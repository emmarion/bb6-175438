(* lin3xs6_z_f14_dead: lin3f14_dead WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f14_dead. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_marg.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e108_l1s lin3e709_body lin3e709_stage.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e707_train lin3e707_token lin3f10_guard lin3xs6_z_f10_guard lin3f12_gap lin3xs6_z_f12_gap lin3e93_sweep lin3e714_reserve lin3xs6_z_e714_reserve lin3f13_dead lin3xs6_z_f13_dead.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f14_dead.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem dead_lift r k b q c g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k -> (c=2 \/ c=4) ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+PK k)) ->
 (BQ (q+PK k)<=Z.of_N g<=64*Y)%Z -> afterM r k b q c s ->
 exists d,vobj s (view k (OFull (g,[])))=Some d /\
 (if b then margin (r+1) Y KE 0 (q+PK k+3) (rN g) d else margin (r+1) Y KV 0 (q+PK k+3) (rN g) d).
Proof.
 intros R0 R1 K Q C Cc Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P & A & B).
 assert (P1:1<=PK k<=PK k) by (unfold PK;lia).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 unfold view. cbn [vobj core lastG].
 destruct b;unfold afterM in F.
 - destruct (units_any r k K1 1 q c s (PK k) R0 K ltac:(discriminate) P1 Q Cc F) as (a & E & G1).
   rewrite E. replace (q+PK k+3) with (3+(q+PK k)) by lia.
   pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf G1) as G2.
   apply (end_r (r+1)%Z) with (k:=K1) (h:=1) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
 - destruct (units_any r k KE 0 q c s (PK k) R0 K ltac:(discriminate) P1 Q Cc F) as (a & E & G1).
   rewrite E. replace (q+PK k+3) with (3+(q+PK k)) by lia.
   pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf G1) as G2.
   apply (end_r (r+1)%Z) with (k:=KE) (h:=0) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
Qed.
