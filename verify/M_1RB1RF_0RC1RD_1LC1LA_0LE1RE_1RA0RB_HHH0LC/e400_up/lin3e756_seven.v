From BusyCoq Require Individual62.
From L3 Require lin3e221_loop lin3e472_room lin3e476_step lin3e584_plan lin3e681_scale lin3e686_select lin3e698_blank lin3e711_scale lin3e729_law lin3e729_outer lin3e738_frame lin3e739_frame lin3e739_last lin3e739_merge lin3e741_law lin3e741_ready lin3e742_level lin3e756_rear lin3e756_step lin3e756_wide.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_plan lin3e221_loop lin3e476_step lin3e686_select.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv altitude lin3e93_sweep.p4 lin3e605_dispatch.inRange startDepth lin3e643_bridge.at_frame lin3e689_law.occupiedAt lin3e694_law.driveReturn.
From L3 Require Import lin3e681_scale.
Local Open Scope nat_scope.
Local Opaque lin3e626_kind.suffix lin3e740_train.trainRoom lin3e740_train.endSize lin3e741_train.bareEnd lin3e684_advance.afterSweep leafAt.
From L3 Require Import lin3e756_wide lin3e756_rear.
Local Open Scope nat_scope.
Local Opaque lin3e729_inner.beforeTwo lin3e653_site.selected lin3e654_focus.pinned lin3e655_edge.lastTail lin3e682_model.cutoff lin3e682_law.atCutoff.
From L3 Require Import lin3e472_room lin3e698_blank lin3e711_scale lin3e729_law lin3e729_outer lin3e738_frame lin3e739_frame lin3e739_merge lin3e739_last lin3e741_law lin3e741_ready lin3e742_level lin3e756_step.
Local Open Scope nat_scope.
Local Opaque finalQ baseRear childExact preservedEdge pricedEdge rearKind rearWidth rearDigit finalScale atSuffix eightBand asFrozen.
Definition details7 r : saved := fun R T =>
 exists w,T=baseRear 7 w R /\ pricedEdge 7 true finalQ r w R /\
 preservedEdge 7 0 w R /\ childExact 7 w.
Definition sizes8 r : sizes := fun t u =>
 exists d,d<4 /\ t=asFrozen r d /\ u=eightSize r d /\ eightBand u /\
 startDepth 8 (reserve_at t u)=1.
Lemma rows7 g r : RowsGuard 3 true finalQ g r 0 Outer (details7 r).
Proof.
 unfold RowsGuard. intros c A.
 destruct (priced_frame 3 true finalQ r c eq_refl A (proj1 (proj1 (proj1 prices_seven))))
   as (R & w & a & site & mid & P & Data & Old & Ch & Visit & Pin & H & U).
 exists R,(baseRear 7 w R),site,mid.
 split;[exact (progress_trans _ _ _ _ P Visit)|].
 split;[exact (edge_tail 7 0 w R Old)|]. split;[exact Pin|].
 split;[exact (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ P H))|]. split;[exact U|].
 exists w. exact (conj eq_refl (conj Data (conj Old Ch))).
Qed.
Lemma ending7 r : EndingGuard 3 (details7 r) (sizes8 r).
Proof.
 unfold EndingGuard. intros R T mid _ V (w & E & Data & Old & Ch). subst T.
 destruct (to_suffix r w R mid Data Old Ch V) as (c & d & v & D & _ & Tail & Path & A).
 destruct (eight_sizes r d) as (K & Room & Band).
 destruct (branch_ready (asFrozen r d) _ Band credit_eight) as (Depth & Pay & Size).
 exists c,(asFrozen r d),(eightSize r d). split;[exact Path|]. split.
 - rewrite K in Tail. unfold eightSize in *. destruct (asFrozen r d).
   + exact (readyWord 3 c _ _ _ _ _ ltac:(lia) Room Pay Size Tail A).
   + assert (L:altitude (level 4) 1+100<=atSuffix).
     { change (ceilingAt 8+100<=atSuffix). pose proof (proj1 (proj2 seven_scale)). pose proof last_size. lia. }
     exact (readyTrain 3 c 1 _ _ _ _ _ (le_n 8) (le_n 1) ltac:(unfold level;lia) L Room Pay Tail A).
 - exists d. exact (conj D (conj eq_refl (conj eq_refl (conj Band Depth)))).
Qed.
