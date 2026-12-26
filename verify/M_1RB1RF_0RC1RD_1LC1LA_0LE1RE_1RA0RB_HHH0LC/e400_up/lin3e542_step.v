From L3 Require lin3e20_zone lin3e223_place lin3e521_scale lin3e529_join lin3e540_visit lin3e541_phase lin3e541_weight lin3e542_clock lin3e542_height.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
Local Open Scope nat_scope.
Local Opaque lin3e529_send.pricePair lin3e529_send.paidOut lin3e280_gap.coin lin3e258_forecast.forecast bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e529_send.paidOut.
Local Opaque lin3e529_rows.quote.
From L3 Require Import lin3e529_join.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
From L3 Require Import lin3e521_scale.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e521_scale lin3e540_visit lin3e541_phase lin3e541_weight lin3e542_height lin3e542_clock.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem phase_step ka Q a p z b e w d :
 visit ka Q a p z b e w -> phaseAt ka Q a p z d ->
 phaseAt ka (S Q) b e w (d+touchCount a b) /\
 (a<>b -> Q+5=2*origin a d).
Proof.
 intros V. destruct V as [db p z w A|f ds row ss p r a b j e D Stop Scale|
    ds ss C x v p r Scan Space].
 - intros (L & Fit & T). split;[|tauto].
   assert (B:touchCount db db=0) by (destruct db;reflexivity).
   rewrite B,Nat.add_0_r. split;[exact L|]. split;[exact Fit|].
   rewrite (ordinary_sum _ _ _ _ A). lia.
 - intros (L & Fit & T).
   destruct (stop_size _ _ _ _ _ Stop) as [Size Age].
   rewrite D in Size. fold a b j in Size,Age. rewrite Size in Scale.
   pose proof (unique_size (upperP ka) d (S (length ds)) true p Fit Scale) as Eq.
   rewrite <-Eq in Age,Scale,Size. cbn [touchCount origin] in T |- *.
   split;[|intros;lia]. rewrite Nat.add_0_r. split;[exact L|]. split.
   + unfold e. rewrite Size. exact (after_short_size _ _ Scale).
   + unfold newRows. rewrite cleared_sum. cbn [origin]. lia.
 - intros (L & Fit & T).
   destruct (contact_size _ _ _ _ _ _ _ Scan) as [Size Age].
   assert (F:heightFits false p (atDepth (upperP ka) (length ds))).
   { rewrite <-Size. unfold spacing,PEof in Space. unfold heightFits. lia. }
   pose proof (unique_size _ _ _ _ _ Fit F) as Eq.
   rewrite <-Eq in Age,Size. cbn [touchCount origin] in T |- *.
   split;[|intros;lia]. rewrite Nat.add_1_r. split;[lia|]. split.
   + rewrite at_succ,<-Size. exact (after_contact_size _ _ Space).
   + rewrite refill_sum. unfold origin. rewrite Nat.pow_succ_r by lia. lia.
Qed.
