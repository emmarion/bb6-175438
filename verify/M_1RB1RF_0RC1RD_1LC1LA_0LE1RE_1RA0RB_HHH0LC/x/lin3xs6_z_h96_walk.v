(* lin3xs6_z_h96_walk: lin3h96_walk WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3h96_walk. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_marg.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e707_cost lin3e108_l1s lin3e709_body lin3e709_stage.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3f10_stage lin3xs6_z_f10_stage lin3e707_train lin3e707_token lin3f10_guard lin3xs6_z_f10_guard lin3f10_train lin3xs6_z_f10_train lin3f12_gap lin3xs6_z_f12_gap lin3e93_sweep lin3e714_reserve lin3xs6_z_e714_reserve lin3f13_dead lin3xs6_z_f13_dead.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3h96_walk.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition afterR r k (b:bool) q c :=
 if b then snugR r k K1 0 q c else snugR r k KE 1 q c.
Theorem gap_trainR r k b w xs g s :
 rOK r -> 3<=k -> 65<=w -> w+length xs+1<=lin3e707_train.ceiling k ->
 Forall (broad k) xs -> broad k g -> leaving_r r k b w s ->
 exists d,vtrain s (xs++[g])=Some d /\
 afterR r k b (w+length xs+(if b then 0 else 1)) (resM b xs g) d.
Proof.
 intros R0 K Q C B D L.
 destruct b;cbn [afterR leaving_r resM] in *.
 - destruct (large_scale k K) as (A & P & H).
   pose proof (small_cost (P0K k) w ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)).
   destruct xs as [|x xs].
   + destruct D as (U & V).
     destruct (unwrap_r r (p4 (PK k)) 1 w s g R0 ltac:(lia) ltac:(lia) L ltac:(lia) V) as (a & E & F).
     change (snugR r k K1 0 w (4+rN g mod 2) a) in F.
     exists a. cbn [app vtrain length]. rewrite E. split;[reflexivity|].
     replace (w+0+0) with w by lia. exact F.
   + inversion B as [|? ? (U & V) T];subst.
     destruct (unwrap_r r (p4 (PK k)) 1 w s x R0 ltac:(lia) ltac:(lia) L ltac:(lia) V) as (a & E & F).
     change (snugR r k K1 0 w (4+rN x mod 2) a) in F.
     cbn [app vtrain length] in C |- *. rewrite E.
     destruct (broad_train_r r k K1 0 _ _ R0 K ltac:(discriminate) T D w _ _ ltac:(lia) ltac:(lia) F) as (d & Y & Z).
     replace (w+S (length xs)+0) with (w+length xs+1) by lia.
     exists d;auto.
 - destruct (broad_train_r r k KE 1 _ _ R0 K ltac:(discriminate) B D w _ _ ltac:(lia) C L) as (d & Y & Z).
   exists d;auto.
Qed.
Definition deadR r Y (b:bool) q c :=
 if b then margin r Y KE 1 q c else margin r Y KV 1 q c.
Theorem dead_liftR r k b q c g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k -> (c=2 \/ c=4) ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+PK k)) ->
 (BQ (q+PK k)<=Z.of_N g<=64*Y)%Z -> afterR r k b q c s ->
 exists d,vobj s (view k (OFull (g,[])))=Some d /\
 deadR (r+1) Y b (q+PK k+(if b then 2 else 3)) (rN g) d.
Proof.
 intros R0 R1 K Q C Cc Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P & A & B).
 assert (P1:1<=PK k<=PK k) by (unfold PK;lia).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 unfold view. cbn [vobj core lastG].
 destruct b;unfold afterR in F;unfold deadR.
 - destruct (units_any r k K1 0 q c s (PK k) R0 K ltac:(discriminate) P1 Q Cc F) as (a & E & G1).
   rewrite E. replace (q+PK k+2) with (2+(q+PK k)) by lia.
   pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf G1) as G2.
   apply (end_r (r+1)%Z) with (k:=K1) (h:=0) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
 - destruct (units_any r k KE 1 q c s (PK k) R0 K ltac:(discriminate) P1 Q Cc F) as (a & E & G1).
   rewrite E. replace (q+PK k+3) with (3+(q+PK k)) by lia.
   pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf G1) as G2.
   apply (end_r (r+1)%Z) with (k:=KE) (h:=1) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
Qed.
