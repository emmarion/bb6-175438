From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e707_token lin3e108_l1s lin3e708_shape lin3e331_unit lin3e51_sweepv lin3e107_cfold lin3e709_body lin3e709_stage.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e9_inv lin3e108_l1 lin3e12_ret lin3e17_val lin3d31_child lin3e107_sweep lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wordSide k o := objsV [view k o].
Lemma render_word k G n m o os R :
 3<=k -> emitted k G n m o ->
 den (runsL k (o::os) R) 0inf=
 wordSide k o (trailR (pending o) (den (runsL k os R) 0inf)).
Proof.
 intros K D. pose proof (proj1 (large_scale k K)) as U.
 destruct D as [g xs A B X Y|p t g xs L T A B X Y].
 - unfold wordSide,view. cbn [runsL fst snd pending core lastG objsV].
   unfold runsA. rewrite trRuns_den,endRuns_den,trailRuns_den,dts_train by (unfold PK;lia). reflexivity.
 - unfold wordSide,view. cbn [runsL pending core lastG objsV].
   unfold leanRuns. rewrite trailRuns_den,trRuns_den,endRuns_den,trailRuns_den.
   rewrite lean_fast,markers,map_app,lin3d31_child.trainR_app,dts_train by lia. reflexivity.
Qed.
Lemma word_law k o s d :
 vobj s (view k o)=Some d ->
 StepOKC s (wordSide k o) (olen [view k o]) d.
Proof.
 intro E. apply sweep_lawC. unfold view in *. cbn [vsweepX vobjX]. rewrite E. reflexivity.
Qed.
