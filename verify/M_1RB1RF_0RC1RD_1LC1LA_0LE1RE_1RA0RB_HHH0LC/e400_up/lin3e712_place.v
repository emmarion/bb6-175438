From L3 Require lin3e103_asc lin3e223_place lin3e257_measured lin3e41_tow lin3e504_hist lin3e525_plan lin3e540_touch lin3e570_row lin3e659_bound lin3e661_place lin3e664_head lin3e664_prefix lin3e664_solid lin3e669_origin lin3e672_lean lin3e702_case lin3e712_zero.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e664_prefix lin3e257_measured lin3e504_hist lin3e669_origin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e570_row lin3e659_bound lin3e664_head.
Local Open Scope nat_scope.
Local Opaque wideMarker lin3e573_order.capital rowPrice lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e671_law.rootDate.
From L3 Require Import lin3e525_plan lin3e223_place lin3e540_touch lin3e672_lean lin3e702_case lin3e664_solid lin3e712_zero lin3e661_place lin3e103_asc.
Import ListNotations.
Local Open Scope nat_scope.
Theorem insert_front d r u T :
 viable d r -> wideMarker d r u=0 -> pays d r u ->
 walks (dP d) (rowIn d r u) [([],None,None)] T [installed d r u 0] T.
Proof.
 intros V Z P.
 assert (Test:permit d r u) by (intros i I;lia).
 assert (A:intact d r u 0) by constructor.
 pose proof (proj2 (place_again _ _ _ 0 V Test A ltac:(lia) P)) as Act.
 rewrite Z in Act. intros X G. exact (ascV_W _ _ _ _ _ _ (Act X) G T).
Qed.
Definition finalUnit k q :=
 installed (lowD k 3) (lin3e504_hist.due k 0) (S q) 0.
Theorem lower_insert k q T :
 7<=k -> lowerBand k q ->
 walks (upperP k) (atDate k (S q)) [([],None,None)] T [finalUnit k q] T.
Proof.
 intros K H. destruct (lower_zero k q K H) as [Z P].
 pose proof (insert_front _ _ _ T (proj1 (bottom_ready k K)) Z P) as A.
 rewrite bottom_cash in A by lia. rewrite amount_at in A. exact A.
Qed.
