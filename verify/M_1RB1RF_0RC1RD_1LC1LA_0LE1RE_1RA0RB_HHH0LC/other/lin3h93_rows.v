From L3 Require lin3e20_zone lin3e323_base lin3e41_tow lin3e570_row lin3e594_prefix lin3e662_split lin3e716_iter lin3e716_rear lin3e729_slots lin3e766_roll lin3f27_link.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e323_base lin3e570_row lin3e594_prefix.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_rear lin3e716_iter.
Local Open Scope nat_scope.
Lemma remainder_at d r u h G a b z R n :
 lin3e662_split.remainderRuns d r u h G a b z R=
 remainderAt d r u (u/2) h (lin3e729_slots.slotRuns (dP d) (n,G,a,b) (runsZ (Pnx (dP d)) z R)).
Proof.
 unfold lin3e662_split.remainderRuns,remainderAt,lin3e729_slots.slotRuns,passGaps,saved,lin3e570_row.rowList.
 cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
Theorem full_rows d r u t v X :
 trailRuns (passGaps d r (u+t) (savedCount d r u (u/2) t)) (rearAfter d r u (u/2) t (lin3e729_slots.slotRuns (dP d) v X))=
 lin3f27_link.rowRuns d r u (u+t) v X.
Proof.
 unfold lin3f27_link.rowRuns,lin3e766_roll.afterPasses. replace (u+t-u) with t by lia. reflexivity.
Qed.
Theorem full_rowsE d r u h t m sc v X :
 h=u/2 -> m=u+t -> sc=savedCount d r u h t ->
 trailRuns (passGaps d r m sc) (rearAfter d r u h t (lin3e729_slots.slotRuns (dP d) v X))=
 lin3f27_link.rowRuns d r u m v X.
Proof. intros -> -> ->. exact (full_rows d r u t v X). Qed.
