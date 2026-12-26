From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e707_token lin3e108_l1s lin3e707_train lin3e331_unit lin3e107_cfold lin3e709_body.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e9_inv lin3e708_chain lin3e709_cycle lin3e709_render lin3e705_gate lin3e705_end lin3e708_row lin3e709_unpaid lin3e709_finish lin3e709_walk lin3e702_case lin3e221_loop lin3e709_stock lin3e760_motion.
Import ListNotations.
From L3 Require Import lin3e758_cash lin3e758_cost lin3e709_stage lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem met_series_walk k G n t u os :
 3<=k -> series k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2<=ceiling k+t ->
 phase k f q s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  StepOKC s obj len d /\ (valid s -> expense s len d) /\ leaving k b w d /\
  Forall (broad k) xs /\
  (exists pre o,os=pre++[o] /\ lin3e709_body.pending o=xs++[G]) /\
  w+length xs+1+t=q+u*(PK k+3)+n+(if b then 1 else 0) /\
  (forall R,den (runsL k os R) 0inf=obj (trailR (xs++[G]) (den R 0inf))).
Proof.
 intros K H. induction H as [m o M N D | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   destruct (word_read k G n m o f q s K Q ltac:(lia) D F) as (a & E & A).
   destruct (emission_counts _ _ _ _ _ D) as (_ & _ & L & I & xs & Y & B).
   rewrite Y,length_app in I. cbn [length] in I.
   exists a,(q+length (core k o)+tip f),xs,(wordSide k o),(olen [view k o]).
   split;[exact (word_law _ _ _ _ E)|].
   split;[intro Vs;exact (full_cost s _ _ a Vs E)|].
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   split;[exact A|]. split;[exact B|]. split;[exists (@nil obL),o;auto|]. split.
   + unfold tip. destruct f;lia.
   + intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Y. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   pose proof (series_bound _ _ _ _ _ _ H).
   destruct (whole_read k t m o f q s K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & xs & obj & len & L & Bill & U & B & (pre & last & O & X) & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepOKC_trans _ _ _ _ _ _ _ (word_law _ _ _ _ E)
    (StepOKC_trans _ _ _ _ _ _ _ (vtrainC_ok _ _ _ V) L)) as P.
   exists e,w,xs. do 2 eexists. split;[exact P|]. split.
   { intro Vs. pose proof (stay_valid _ _ _ _ Vs (word_law _ _ _ _ E)) as Va.
     pose proof (stay_valid _ _ _ _ Va (vtrainC_ok _ _ _ V)) as Vd.
     exact (plus_cost _ _ _ _ _ (full_cost s _ _ a Vs E)
       (plus_cost _ _ _ _ _ (train_cost _ _ _ Va V) (Bill Vd))). }
   split;[exact U|]. split;[exact B|]. split.
   + exists (o::pre),last. rewrite O. auto.
   + split.
     * unfold q1 in I. lia.
     * intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
Theorem met_read_stock n q g s :
 let k:=level n in
 7<=k -> lowerBand k q -> Nat.even (S n)=true -> leftCount (S n)=1 ->
 (L6K k<=g)%N -> snug k K1 0 (PK k+7) 2 s ->
 exists d obj len,StepOKC s obj len d /\ (valid s -> expense s len d) /\
 atGap k (Nat.even (stock n q)) (sweepSize n q) d /\
 (forall R,den (runsL k (objects n q g) R) 0inf=obj (trailR [g] (den R 0inf))).
Proof.
 intros k K H E L P F.
 destruct (object_series n q g K H P) as (A & B).
 unfold tailSeed in A. rewrite E,L in A. fold k in A,B.
 change (series k g (tailWait q) 3 (stock n q) (objects n q g)) in A.
 pose proof (proj1 (large_scale k ltac:(lia))) as U.
 destruct (met_series_walk k _ _ _ _ _ ltac:(lia) A
    false (PK k+7) s ltac:(unfold PK;lia) ltac:(lia) F)
   as (a & w & xs & obj & len & D & Bill & V & X & (pre & o & O & I) & Y & Z).
 change (lastSide false (stock n q)) with (Nat.even (stock n q)) in V,Y.
 rewrite (oldest_exact _ _ _ _ _ K H P O) in I.
 apply app_inv_tail in I. subst xs.
 destruct (fourth_room n q K H) as (_ & _ & _ & R).
 pose proof (proj1 (fourth_amount k q K H)) as J. fold k in R. rewrite <-R in J.
 destruct (three_res k _ (tailWait q) ltac:(lia) ltac:(unfold tailWait;lia) J X)
    as (x & y & z & T & M).
 change (lastThree n q=[x;y;z]) in T.
 rewrite T in X,Y,Z. cbn [length] in Y.
 assert (S0:64<=w /\ w+3<=ceiling k).
 { assert (Q:5<=tailWait q) by (unfold tailWait;lia).
   destruct (Nat.even (stock n q));unfold PK in *;lia. }
 destruct (final_train k (Nat.even (stock n q)) w a x y z ltac:(lia) (proj1 S0) (proj2 S0) X M V)
   as (d & H1 & H2).
 pose proof (StepOKC_trans _ _ _ _ _ _ _ D (vtrainC_ok _ _ _ H1)) as Step.
 exists d. do 2 eexists. split;[exact Step|]. split.
 { intro Vs. exact (plus_cost _ _ _ _ _ (Bill Vs) (train_cost _ _ _ (stay_valid _ _ _ _ Vs D) H1)). }
 split.
 - unfold sweepSize. fold k.
   replace (PK k+7+stock n q*(PK k+3)+tailWait q-4)
    with (w+3-(if Nat.even (stock n q) then 1 else 0))
    by (destruct (Nat.even (stock n q));lia). exact H2.
 - intro r. rewrite Z,trailR_app,markers. reflexivity.
Qed.
