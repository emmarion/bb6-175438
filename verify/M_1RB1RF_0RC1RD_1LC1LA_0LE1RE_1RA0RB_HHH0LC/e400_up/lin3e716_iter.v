From BusyCoq Require Individual62 TM.
From L3 Require lin3e318_three lin3e39_inst lin3e41_tow lin3e570_row lin3e659_bound lin3e663_drift lin3e664_prefix lin3e665_align lin3e666_tail lin3e674_clock lin3e675_iterate lin3e675_zero lin3e695_drop lin3e695_turn lin3e716_rear lin3e716_turn lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e39_inst lin3e41_tow lin3e318_three lin3e570_row lin3e659_bound lin3e663_drift lin3e664_prefix lin3e666_tail lin3e674_clock lin3e675_zero lin3e675_iterate lin3e695_drop lin3e695_turn.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_rear lin3e665_align lin3e716_turn.
Local Open Scope nat_scope.
Definition savedCount d r u m t :=
 match t with 0=>m | S a=>wideMarker d r (u+a) end.
Fixpoint rearAfter d r u m t B :=
 match t with
 | 0=>B
 | S a=>putRear d r (u+a) (savedCount d r u m a) (rearAfter d r u m a B)
 end.
Definition canKeep d r u m :=
 m<=u /\ fitsRow d r u m /\ forced d r u /\ digitOK d r u /\ permit d r u.
Lemma keep_later d r u m i :
 viable d r -> dlam d=lamT i -> rapid d -> durable d r u ->
 m<=u -> fitsRow d r u m -> forced d r u -> markedFrom d r u ->
 forall t,canKeep d r (u+t) (savedCount d r u m t).
Proof.
 intros V L A Long H J F I t.
 assert (Y:forall a,forced d r (u+a)).
 { intro a. exact (proj1 (drift _ _ _ _ a (proj1 V) (proj1 (proj2 (proj2 V))) L F)). }
 assert (N:savedCount d r u m t<=u+t /\ fitsRow d r (u+t) (savedCount d r u m t)).
 { destruct t as [|t];cbn [savedCount].
   - rewrite Nat.add_0_r. split;assumption.
   - rewrite Nat.add_succ_r. split;[|exact (next_fits _ _ _ _ V L A (Y t))].
     pose proof (proj1 (usable d r (u+t) V)). pose proof (Nat.Div0.mul_div_le (u+t) 2). lia. }
 exact (conj (proj1 N) (conj (proj2 N) (conj (Y t)
   (conj (digits_from d r i u V L I F (u+t) ltac:(lia))
     (permit_later _ _ _ _ V L F Long (u+t) ltac:(lia)))))).
Qed.
Theorem run_kept A d r u m R z c B b t :
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) b A ->
 viable d r -> rapid d -> linedUp d ->
 (forall a,canKeep d r (u+a) (savedCount d r u m a)) ->
 A R u z c -> kept d r u m R z B -> u+t<=b ->
 exists T post dst,c -[tm]->* dst /\ A T (u+t) post dst /\
 kept d r (u+t) (savedCount d r u m t) T post (rearAfter d r u m t B).
Proof.
 intros Flex Walk V Rap L Next H Old. induction t as [|t IH];intro E.
 - rewrite Nat.add_0_r. exists R,z,c. split;[apply evstep_refl|exact (conj H Old)].
 - destruct (IH ltac:(lia)) as (T & w & y & Run & At & I).
   destruct (Next t) as (M & J & F & D & P).
   destruct (turn_kept _ _ _ _ _ _ _ V Rap L P I M J F D)
      as (Y & pre & T1 & post & Eq & Act & End).
   rewrite Nat.add_succ_r in E |- *.
   destruct (Walk Y _ _ _ _ _ E (Flex _ _ _ _ _ _ At Eq) Act) as (dst & U & Done).
   exists T1,post,dst. split;[|exact (conj Done End)].
   exact (evstep_trans _ _ _ _ Run (progress_evstep _ _ _ U)).
Qed.
