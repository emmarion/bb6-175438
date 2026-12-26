From L3 Require lin3e103_asc lin3e20_zone lin3e227_upper lin3e318_three lin3e39_inst lin3e41_tow lin3e570_row lin3e573_order lin3e594_pass lin3e594_prefix lin3e659_bound lin3e661_place lin3e663_drift lin3e664_head lin3e664_prefix lin3e664_solid lin3e672_lean lin3e672_return lin3e675_drop lin3e675_zero lin3e695_drop lin3e695_turn lin3e716_rear lin3e9_inv.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e39_inst lin3e41_tow lin3e227_upper lin3e318_three lin3e570_row lin3e573_order lin3e594_prefix lin3e594_pass lin3e659_bound lin3e661_place lin3e663_drift lin3e664_solid lin3e664_prefix lin3e664_head lin3e672_lean lin3e672_return lin3e675_drop lin3e675_zero lin3e695_drop lin3e695_turn.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker valueAt lin3e678_scale.dropScale tollL.
From L3 Require Import lin3e716_rear lin3e9_inv lin3e103_asc.
Local Open Scope nat_scope.
Definition digitOK d r u :=
 (valueAt d r u (wideMarker d r u) mod mZ (dh d)=dc d)%Z.
Lemma digits_from d r i u :
 viable d r -> dlam d=lamT i -> markedFrom d r u -> forced d r u ->
 forall v,u<=v -> digitOK d r v.
Proof.
 intros V L I F v J. unfold digitOK. apply I;[exact J|].
 pose proof (proj2 (drift _ _ _ _ (v-u) (proj1 V) (proj1 (proj2 (proj2 V))) L F)) as C.
 replace (u+(v-u)) with v in C by lia.
 pose proof (proj1 (usable d r u V)). lia.
Qed.
Theorem turn_kept d r u m R z B :
 let P:=dP d in let h:=wideMarker d r u in
 viable d r -> rapid d -> linedUp d -> permit d r u -> kept d r u m R z B ->
 m<=u -> fitsRow d r u m -> forced d r u -> digitOK d r u ->
 exists Y pre T post,runsZ P z R=runsZ P pre Y /\
 walks P (rowIn d r u) pre Y post T /\ kept d r (S u) h T post (putRear d r u m B).
Proof.
 intros P h V A L Test Old M J F Digit.
 unfold fitsRow in J. fold h in J.
 assert (H:h<=m) by (destruct J as [J|[J _]];lia).
 destruct (usable _ _ u V) as (_ & New & Bounds).
 unfold putRear. fold h P. destruct (Z.leb (tollL P) (valueAt d r u h)) eqn:Cost.
 - apply Z.leb_le in Cost.
   pose proof (proj2 (place_again d r u m V Test (proj1 Old) H Cost)) as Act.
   pose proof (proj2 (take_intact _ _ _ _ _ H (proj1 Old))) as E0.
   unfold h in E0. rewrite E0 in Act.
   set (Y:=remainderAt d r u m h B).
   exists Y,[(passGaps d r u h,@None N,@None N)],Y,[installed d r u h].
   split;[exact (cut_kept _ _ _ _ _ _ _ _ Old H)|]. split;[|exact (keep_paid _ _ _ _ _ New)].
   intros X G. exact (ascV_W _ _ _ _ _ _ (Act X) G Y).
 - apply Z.leb_gt in Cost.
   assert (J0:h<m) by (destruct J as [J|[_ J]];[exact J|unfold pays in J;fold P h in J;lia]).
   pose proof (proj1 (take_intact _ _ _ _ _ H (proj1 Old))) as I.
   pose proof (proj1 V) as D.
   assert (Steps:paidSteps d r u h).
   { intros j E. split;[|exact (Test _ E)].
     exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (Bounds j E))). }
   set (Y:=remainderAt d r u m (S h) B).
   set (K:=fall d (valueAt d r u h)).
   exists Y,[(passGaps d r u (S h),@None N,@None N)],(behindLean d r u h K Y),(afterLean d r u h).
   split;[exact (cut_kept _ _ _ _ _ _ _ _ Old J0)|]. split;[|exact (keep_lean _ _ _ _ _ _ New)].
   rewrite pass_more. exact (drop_walk d r u h K Y V A ltac:(lia) I Steps (conj F Cost)
    (proj2 (aligned_drop d _ L Digit (conj F Cost)))).
Qed.
