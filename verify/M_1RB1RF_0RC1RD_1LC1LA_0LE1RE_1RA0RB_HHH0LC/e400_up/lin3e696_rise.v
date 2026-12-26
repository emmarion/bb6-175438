From L3 Require lin3e227_upper lin3e257_measured lin3e259_index lin3e318_three lin3e38_fin lin3e41_tow lin3e504_hist lin3e504_update lin3e546_gate lin3e548_cut lin3e570_row lin3e573_order lin3e663_drift lin3e664_prefix lin3e665_align lin3e669_align lin3e669_origin lin3e675_zero lin3e695_edge.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e548_cut lin3e573_order lin3e664_prefix lin3e663_drift lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e675_zero.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque fitsRow forced lin3e606_gate.LevelInv.
From L3 Require Import lin3e695_edge lin3e570_row lin3e227_upper lin3e318_three lin3e665_align lin3e669_align lin3e546_gate lin3e504_update lin3e38_fin.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker capital rowPrice valueAt.
Local Transparent fitsRow forced.
Lemma large_next d r u j :
 viable d r -> rapid d -> (50<=dlam d)%Z -> j<=u ->
 (dM d<valueAt d r u j)%Z ->
 (tollL (dP d)<=valueAt d r (S u) j)%Z.
Proof.
 intros [D _] (_ & G & B & _ & _ & T) L J U.
 rewrite aged_mark by assumption. nia.
Qed.
Local Transparent capital.
Lemma root_spent k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e548_cut.firstOver k C ->
 (dM d<valueAt d r C (markerAt 2 C))%Z.
Proof.
 intros d r K H.
 pose proof (proj1 (proj2 (first_prefix k C K H))) as M.
 unfold d,r. rewrite bottom_price by lia. unfold mark. rewrite written_value by lia.
 change (lin3e38_fin.M2K k<old k (S C) (markerAt 2 C))%Z.
 apply Z.nle_gt. intro N. apply (proj2 H).
 exact (proj2 (limit_iff k C ltac:(lia)) N).
Qed.
Lemma root_next k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e548_cut.firstOver k C ->
 fitsRow d r (S C) (markerAt 2 C) /\ forced d r (S C).
Proof.
 intros d r K F. destruct (bottom_ready k K) as [V A].
 assert (H:(tollL (dP d)<=rowPrice d r (S C))%Z).
 { change (tollL (dP d)<=valueAt d r (S C) (S C/2))%Z.
   replace (S C/2) with (markerAt 2 C) by (unfold markerAt;rewrite Nat.add_1_r;reflexivity).
   exact (large_next d r C _ V A ltac:(change (50<=68317413376)%Z;lia)
      (proj1 (proj2 (first_prefix k C K F))) (root_spent _ _ K F)). }
 pose proof (proj2 (first_iff d r (S C) V A) H) as T.
 split;[unfold markerAt;rewrite Nat.add_1_r;exact T|exact (forced_fit d r _ A T)].
Qed.
