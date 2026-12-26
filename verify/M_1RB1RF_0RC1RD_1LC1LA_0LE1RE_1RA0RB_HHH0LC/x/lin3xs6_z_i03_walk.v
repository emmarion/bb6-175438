(* lin3xs6_z_i03_walk: lin3i03_walk WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i03_walk. *)
From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e108_l1s lin3e331_unit lin3e107_cfold lin3e709_body lin3e709_stage.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_inv lin3f10_stage lin3xs6_z_f10_stage lin3f10_cycle lin3xs6_z_f10_cycle lin3e709_walk lin3e709_render lin3e707_train lin3e707_token lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3i03_meter.
From L3 Require Import lin3i03_walk.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem series_walkR r k G n t u os :
 rOK r -> 3<=k -> seriesW k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2<=lin3e707_train.ceiling k+t ->
 phase_r r k f q s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  StepM s obj len d /\ leaving_r r k b w d /\ q+u*(PK k+3)<=w+1 /\
  Forall (broad k) xs /\
  (exists pre o,os=pre++[o] /\ pending o=xs++[G]) /\
  w+length xs+1+t=q+u*(PK k+3)+n+(if b then 1 else 0) /\
  (forall R,den (runsL k os R) 0inf=obj (trailR (xs++[G]) (den R 0inf))).
Proof.
 intros R0 K H. induction H as [m o M N D | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   destruct (word_read_r r k G n m o f q s R0 K Q ltac:(lia) D F) as (a & E & A).
   destruct (emission_counts _ _ _ _ _ D) as (_ & _ & L & I & xs & Y & B).
   rewrite Y,length_app in I. cbn [length] in I.
   exists a,(q+length (core k o)+tip f),xs,(wordSide k o),(olen [view k o]).
   split;[exact (wordM_law _ _ _ _ E)|].
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   split;[exact A|]. split;[unfold tip;destruct f;lia|].
   split;[exact B|]. split;[exists (@nil obL),o;auto|]. split.
   + unfold tip. destruct f;lia.
   + intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Y. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesW_bound _ _ _ _ _ _ H) as (Bd & U1).
   destruct (whole_read_r r k t m o f q s R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & xs & obj & len & L & U & W0 & B & (pre & last & O & X) & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E)
    (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) L)) as P.
   exists e,w,xs. do 2 eexists. split;[exact P|].
   split;[exact U|]. split;[unfold q1 in W0;lia|]. split;[exact B|]. split.
   + exists (o::pre),last. rewrite O. auto.
   + split.
     * unfold q1 in I. lia.
     * intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
