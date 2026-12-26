From L3 Require lin3e34_tr lin3e38_lvl lin3e41_tow lin3e42_fast lin3e437_six lin3e550_first lin3e554_source lin3e564_request lin3e565_seed lin3e565_tail lin3e570_block lin3e570_ready lin3e570_row lin3e596_link lin3e647_price lin3e650_second lin3e658_lower lin3e665_early lin3e695_line lin3e695_low lin3e729_row lin3e767_fund lin3e772_rich lin3e774_inside.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr lin3e41_tow lin3e570_row.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e437_six lin3e554_source lin3e650_second lin3e658_lower lin3e665_early lin3e695_line lin3e695_low.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
From L3 Require Import lin3e38_lvl.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter.
From L3 Require Import lin3e42_fast lin3e550_first lin3e565_seed lin3e565_tail lin3e570_block lin3e564_request lin3e570_ready lin3e596_link lin3e647_price lin3e729_row lin3e767_fund lin3e772_rich lin3e774_inside.
Local Open Scope nat_scope.
Local Opaque initialUpper rowPrice.
Lemma second_ready k x m :
 let d:=secondD k in let r:=initialUpper k in
 7<=k -> firstPrice k x -> x<=m -> priceStop d r (S m) x /\ readyRow d r 1 x (S m).
Proof.
 intros d r K X L.
 destruct (proj1 (second_loss k x K X)) as (Lv & Pos & _ & (Low & _) & Fail).
 split.
 - split;[lia|]. split;[right;exact Fail|].
   intros i I. exact (proj2 (price_bounds _ _ _ (regular_paid3 k x i ltac:(lia) X I))).
 - intro J.
   split;[exact (conj Lv (conj (regPL k 2 ltac:(lia)) (conj Pos Low)))|].
   split;[reflexivity|].
   split;[exact (proj1 (proj2 (extend_second k x K X)))|].
   exact (conj (later_second k x K X) (conj (second_lined k K) (second_marks k x K X))).
Qed.
Lemma second_room k x :
 let d:=secondD k in let r:=initialUpper k in
 7<=k -> firstPrice k x -> x=S (thirdDate (thirdLength x)) ->
 trainPrice d (rowPrice d r x) ->
 (MRof (dP d) (rowPrice d r x)<=Z.of_N (slotFee d r x)-4)%Z.
Proof.
 intros d r K X H Band.
 destruct (regular_link k x (riseHeight k+3) ltac:(lia) X (le_n _))
   as (_ & _ & _ & Size & _ & _ & _ & _ & Pay & _).
 refine (full_paid _ _ _ _ (regA_PL k 2 ltac:(lia)) (block_rich _ _ _ Size (Pay _ (le_n _))) _
   (proj2 (train_limits d _ (regPL k 2 ltac:(lia)) Band))).
 exact (proj1 (price_bounds _ _ _ (regular_paid3 k x (thirdDate (thirdLength x)) ltac:(lia) X ltac:(lia)))).
Qed.
