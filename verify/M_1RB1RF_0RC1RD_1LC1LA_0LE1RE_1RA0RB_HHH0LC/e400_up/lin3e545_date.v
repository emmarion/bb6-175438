From L3 Require lin3e20_zone lin3e223_place lin3e227_start lin3e521_scale lin3e540_blocks lin3e540_entry lin3e540_visit lin3e541_weight lin3e542_clock lin3e542_height lin3e542_step lin3e545_build lin3e545_layout lin3e545_return.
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
From L3 Require Import lin3e521_scale lin3e540_visit lin3e540_blocks lin3e227_start lin3e540_entry lin3e541_weight lin3e542_height lin3e542_clock lin3e542_step.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e545_layout lin3e545_build lin3e545_return.
Local Open Scope nat_scope.
Theorem date_rows ka Q a p z b e w d :
 visit ka Q a p z b e w -> phaseAt ka Q a p z d ->
 built d (Q+4) z -> built (d+touchCount a b) (S Q+4) w.
Proof.
 intros V A T.
 pose proof (phase_step _ _ _ _ _ _ _ _ _ V A) as [_ E].
 destruct A as (D & F & B).
 destruct V as [db p z w A|f ds row ss p r a b j e K H Scale|ds ss C x v p r Scan Space].
 - replace (d+touchCount db db) with d by (destruct db;cbn [touchCount];lia).
   exact (regular_rows _ _ _ _ A _ _ T).
 - destruct (stop_size _ _ _ _ _ H) as [Size Age].
   rewrite K in Size. fold a j in Size. rewrite Size in Scale.
   pose proof (unique_size _ d _ true _ F Scale) as Y.
   subst d. cbn [touchCount]. rewrite Nat.add_0_r.
   exact (stopped_rows _ _ _ _ _ H _ _ T).
 - destruct (contact_size _ _ _ _ _ _ _ Scan) as [Size Age].
   assert (U:heightFits false p (atDepth (upperP ka) (length ds))).
   { rewrite <-Size. unfold heightFits. unfold spacing,PEof in Space. lia. }
   pose proof (unique_size _ _ _ _ _ F U) as Y. subst d.
   cbn [touchCount]. rewrite Nat.add_1_r.
   apply (contact_rows _ _ _ _ _ _ _ Scan);[|exact T].
   specialize (E ltac:(discriminate)). unfold origin in E. change (S (Q+4)=4*4^length ds). lia.
Qed.
Definition allRows ka Q a p z d :=
 phaseAt ka Q a p z d /\ built d (Q+4) z.
Theorem mixed_rows ka Q q a p z d b e w :
 allRows ka Q a p z d -> schedule ka Q q a p z b e w ->
 exists f, allRows ka (Q+q) b e w f.
Proof.
 revert Q a p z d. induction q as [|q IH];intros Q a p z d I T.
 - destruct T as (-> & -> & ->). rewrite Nat.add_0_r. exists d. exact I.
 - destruct T as (u & g & v & V & Y). destruct I as [P B].
   rewrite Nat.add_succ_r.
   exact (IH (S Q) u g v _ (conj (proj1 (phase_step _ _ _ _ _ _ _ _ _ V P))
       (date_rows _ _ _ _ _ _ _ _ _ V P B)) Y).
Qed.
Theorem layout_at ka q j b e w :
 schedule ka 0 q true (firstHeight ka) (zStart ka j) b e w ->
 exists d, allRows ka q b e w d.
Proof.
 intro T. apply (mixed_rows ka 0 q true (firstHeight ka) (zStart ka j) 1 b e w);[|exact T].
 split;[exact (first_phase _ _)|].
 split;[split;[lia|split;reflexivity]|exact I].
Qed.
