From L3 Require lin3e257_measured lin3e504_class lin3e504_hist lin3e548_cut lin3e669_origin lin3e695_turn.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e548_cut lin3e257_measured lin3e504_hist lin3e669_origin lin3e695_turn.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque firstTest lin3e663_drift.forced lin3e606_gate.LevelInv.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
Local Transparent lin3e663_drift.forced.
From L3 Require Import lin3e504_class.
Local Open Scope nat_scope.
Lemma root_later k C :
 7<=k -> lin3e548_cut.firstOver k C ->
 markedFrom (lowD k 3) (lin3e504_hist.due k 0) (S C).
Proof.
 intros K F Q j L J.
 pose proof (bottom_age k C K F). pose proof (Nat.Div0.mul_div_le (S C) 2).
 rewrite bottom_price by lia.
 exact (proj2 (lin3e504_class.marker_class k (S Q) j ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
