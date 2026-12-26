From L3 Require lin3e20_zone lin3e223_place lin3e38_lvl lin3e41_tow lin3e584_row lin3e684_depth lin3f27_fold lin3f63_eight.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e223_place.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e712_rest.previousGaps.
From L3 Require Import lin3e223_place.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Transparent lin3e223_place.upperP.
Lemma lift_top k z j : k=z+7 -> j=3+z ->
 lin3f27_fold.liftP j (Pnx (lin3e223_place.upperP k))=dP (profile k (S z)).
Proof.
 intros K J. change (Pnx (lin3e223_place.upperP k)) with (lin3e38_lvl.PL k 2).
 rewrite lin3f63_eight.lift_PL,lin3e684_depth.price_at. f_equal. lia.
Qed.
