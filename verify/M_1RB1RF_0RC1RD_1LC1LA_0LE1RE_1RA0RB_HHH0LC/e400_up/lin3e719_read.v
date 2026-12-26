From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law lin3e702_case lin3e715_mark lin3e715_walk lin3e716_iter lin3e718_object lin3e719_all lin3e719_back lin3e719_rewind lin3e719_room lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e718_object lin3e716_iter lin3e259_index lin3e702_case lin3e715_mark.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e221_loop lin3e715_walk lin3e719_back lin3e719_rewind lin3e719_all lin3e719_room.
Local Open Scope nat_scope.
Local Opaque joinedSize.
Theorem return_rear n q c B :
 let k:=level n in let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> lowerBand k q -> wideRoom k q ->
 joinedSweep n q (rearAfter d r C (markerAt 2 C) (countTurns k q) B) c ->
 exists dst,c -[tm]->* dst /\ reading (S n) (upperP k) (afterRootSize n q) B dst.
Proof.
 intros k C d r K H J A.
 destruct (root_space n q K H J) as [L U].
 pose proof (whole_row k q K H J) as S0.
 destruct (rewind (S n) k C (markerAt 2 C) B (countTurns k q) K (le_n _) S0
    (joinedSize n q) c L (Nat.le_trans _ _ _ U (Nat.le_add_r _ _)) A)
    as (dst & y & Run & R & E).
 unfold countTurns in E. cbn [savedCount] in E. fold C in E.
 pose proof (proj1 J) as F. fold C in F.
 replace (C+(q-C)) with q in E by lia. rewrite (proj1 (preceding_count k q K H)) in E.
 exists dst. split;[exact Run|]. unfold afterRootSize,countTurns. fold k C. replace
   (joinedSize n q+S (q-C)*(upperP k+3)+markerAt 2 C-18) with y by lia. exact R.
Qed.
