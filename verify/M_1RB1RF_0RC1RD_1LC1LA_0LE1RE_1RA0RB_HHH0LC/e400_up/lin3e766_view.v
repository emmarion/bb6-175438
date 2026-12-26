From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e257_budget lin3e41_tow lin3e551_read lin3e565_seed lin3e565_tail lin3e570_row lin3e635_stream lin3e647_price lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_quiet lin3e729_row lin3e732_parent lin3e766_roll lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e635_stream lin3e551_read lin3e257_budget lin3e565_seed lin3e647_price lin3e565_tail lin3e729_quiet lin3e729_caller lin3e729_row lin3e732_parent.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_upper.tollL lin3e9_unit.KR lin3e573_order.valueAt lin3e594_prefix.passGaps rowIn lin3e9_unit.AP.
Local Open Scope nat_scope.
Local Opaque rowPrice.
From L3 Require Import lin3e766_roll.
Local Open Scope nat_scope.
Local Opaque returnedRuns rowIn lin3e584_row.profile lin3e584_plan.amount.
Lemma odd_fields d r v u j G :
 v mod 2=1 -> v<=u<=v+3 ->
 clearA u (advanceFields d r v (u-v) (j,G,None,None)).
Proof.
 intros A L B.
 pose proof (Nat.div_mod v 2 ltac:(lia)). pose proof (Nat.div_mod u 2 ltac:(lia)).
 assert (E:u-v=0 \/ u-v=2) by lia.
 destruct E as [->| ->];cbn [advanceFields localNext];eexists; eexists; eexists; reflexivity.
Qed.
Lemma odd_base d r u : 9<=u -> clearA u (returnFields d r u).
Proof.
 intros L. unfold returnFields. apply odd_fields;[unfold thirdDate;rewrite Nat.add_mod by lia;replace (4*thirdLength u) with (2*thirdLength u*2) by lia;rewrite Nat.mod_mul by lia;reflexivity|exact (lin3e565_tail.third_tail _ L)].
Qed.
Lemma odd_parent d r h j u :
 (h=3 \/ h=5) -> parent_age h j<=u<=parent_age h j+3 ->
 clearA u (parentFields d r h j u).
Proof.
 intros H L. unfold parentFields. apply odd_fields;[unfold parent_age;pose proof (Nat.div_mod (h+4*j+4) 2 ltac:(lia));pose proof (Nat.mod_upper_bound (h+4*j+4) 2 ltac:(lia));lia|exact L].
Qed.
Definition retryRow d r u m T :=
 returnedRuns d r u m (returnFields d r u) T.
Theorem retry_row A d r i u m R z c w :
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A ->
 9<=u -> priceStop d r m u -> readyRow d r i u m -> retryTest d r i m u ->
 A R u z c -> returnedRow d r u z w ->
 exists dst,c -[tm]->* dst /\
 A (retryRow d r u m (runsZ (Pnx (dP d)) w R)) m [] dst.
Proof.
 intros Flex Walk U Stop Ready Pay Start (Pres & View & Tail).
 pose proof (roll_retry A d r i u m z R c Flex Walk Stop Ready Pay Start Pres
   ltac:(rewrite View;exact (odd_base d r u U))) as Run.
 rewrite View,Tail in Run. exact Run.
Qed.
Definition retryParent d r h u m T :=
 returnedRuns d r u m (parentFields d r h ((u-h-4)/4) u) T.
Theorem retry_parent A d r i h u m R z c :
 let j:=(u-h-4)/4 in
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A ->
 (h=3 \/ h=5) -> parent_age h j<=u<=parent_age h j+3 ->
 priceStop d r m u -> readyRow d r i u m -> retryTest d r i m u ->
 A R u z c -> present d r u z -> tl z=[] -> visible z=parentFields d r h j u ->
 exists dst,c -[tm]->* dst /\ A (retryParent d r h u m R) m [] dst.
Proof.
 intros j Flex Walk H L Stop Ready Pay Start Pres Tail View.
 pose proof (roll_retry A d r i u m z R c Flex Walk Stop Ready Pay Start Pres
   ltac:(rewrite View;exact (odd_parent d r h j u H L))) as Run.
 rewrite View,Tail in Run. exact Run.
Qed.
