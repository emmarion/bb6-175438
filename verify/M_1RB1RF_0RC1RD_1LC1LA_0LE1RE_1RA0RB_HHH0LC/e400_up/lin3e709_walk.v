From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e707_token lin3e108_l1s lin3e707_train lin3e331_unit lin3e107_cfold lin3e709_body lin3e709_stage.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_inv lin3e708_chain lin3e709_cycle lin3e709_render.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lastSide (f:bool) u := xorb f (Nat.even u).
Lemma nextSide f u : lastSide f (S u)=lastSide (negb f) u.
Proof.
 unfold lastSide. rewrite Nat.even_succ. unfold Nat.odd.
 destruct f,(Nat.even u);reflexivity.
Qed.
Lemma series_bound k G n t u os :
 series k G n t u os -> t<=n.
Proof. induction 1;lia. Qed.
Theorem series_walk k G n t u os :
 3<=k -> series k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2<=ceiling k+t ->
 phase k f q s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  StepOKC s obj len d /\ leaving k b w d /\
  Forall (broad k) xs /\
  (exists pre o,os=pre++[o] /\ pending o=xs++[G]) /\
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
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   split;[exact A|]. split;[exact B|]. split;[exists (@nil obL),o;auto|]. split.
   + unfold tip. destruct f;lia.
   + intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Y. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   pose proof (series_bound _ _ _ _ _ _ H).
   destruct (whole_read k t m o f q s K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & xs & obj & len & L & U & B & (pre & last & O & X) & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepOKC_trans _ _ _ _ _ _ _ (word_law _ _ _ _ E)
    (StepOKC_trans _ _ _ _ _ _ _ (vtrainC_ok _ _ _ V) L)) as P.
   exists e,w,xs. do 2 eexists. split;[exact P|].
   split;[exact U|]. split;[exact B|]. split.
   + exists (o::pre),last. rewrite O. auto.
   + split.
     * unfold q1 in I. lia.
     * intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
