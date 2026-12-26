From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e594_prefix lin3e659_bound lin3e699_pin lin3e700_space lin3e702_case lin3e703_ascent lin3e703_shift lin3e710_exact lin3e710_rear lin3e712_place lin3e712_zero lin3e91_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e257_measured lin3e504_hist.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e659_bound.
Local Open Scope nat_scope.
Local Opaque wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e671_law.rootDate.
From L3 Require Import lin3e20_zone lin3e91_chain lin3e699_pin lin3e700_space lin3e703_ascent lin3e703_shift lin3e223_place lin3e702_case lin3e710_exact lin3e594_prefix lin3e710_rear lin3e712_zero.
Import ListNotations.
From L3 Require Import lin3e712_place.
Local Open Scope nat_scope.
Definition lastObject k q T := runsZ (upperP k) [finalUnit k q] T.
Definition previousGaps k q :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in passGaps d r (S q) (wideMarker d r q).
Theorem no_prefix k q :
 7<=k -> lowerBand k q -> headGaps k q=[] /\ paidHead k q.
Proof.
 intros K H. unfold headGaps,paidHead. rewrite (proj1 (lower_zero k q K H)).
 split;[reflexivity|constructor].
Qed.
Theorem keep_rear n q c T :
 let k:=level n in
 7<=k -> lowerBand k q ->
 upperArrival n (Fb1R (S n)) (S q) (lin3b2_rle.den T 0inf) c ->
 exactHead k q /\ exists dst,c -[tm]->+ dst /\
 readyWith n (Fb1R (S n)) q (externalGap k q) (lastObject k q T) dst.
Proof.
 intros k K H A.
 pose proof (fourth_date k q K (lower_multiplier _ _ H)) as E.
 pose proof (room_to_cross n K) as D. fold k in D. rewrite E in D.
 destruct (walk_exact_gap n (Fb1R (S n)) q T [([],None,None)] c T [finalUnit k q]
   D (chooses_lift k q K H) A (lower_insert k q T K H))
   as (L & G & dst & Run & P).
 split;[exact (conj L (conj G (proj2 (no_prefix k q K H))))|].
 exists dst. exact (conj Run P).
Qed.
