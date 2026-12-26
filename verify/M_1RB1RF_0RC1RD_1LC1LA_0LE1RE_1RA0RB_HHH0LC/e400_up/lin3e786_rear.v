From L3 Require lin3e227_upper lin3e41_tow lin3e437_six lin3e548_cut lin3e554_source lin3e570_row lin3e653_start lin3e659_bound lin3e664_prefix lin3e668_law lin3e695_edge lin3e716_fields lin3e716_iter lin3e729_caller lin3e766_roll lin3e766_view lin3e786_ready.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e227_upper lin3e570_row lin3e659_bound lin3e664_prefix.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL.
From L3 Require Import lin3e716_iter lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e653_start lin3e695_edge lin3e716_fields.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Open Scope nat_scope.
Local Opaque horizonX finalCall rearAfter.
From L3 Require Import lin3e729_caller lin3e766_roll lin3e766_view.
Local Open Scope nat_scope.
Local Opaque initialUpper rowPrice.
From L3 Require Import lin3e786_ready.
Local Open Scope nat_scope.
Local Opaque retryRow lin3e774_inside.trainPrice.
Local Open Scope nat_scope.
Lemma low_rear k C B :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 let m:=finalCall C in
 7<=k -> lin3e548_cut.firstOver k C -> (rowPrice d r x<tollL (dP d))%Z ->
 secondRear k C (afterPasses d r (S x) (x/2) (S m) B).
Proof.
 intros d r x m K F Cheap.
 pose proof (proj1 (final_bounds k C K F)) as J. fold x m in J.
 destruct (second_ready k x m K (computed_second k K) J) as [_ Ready].
 destruct (Ready ltac:(lia)) as (V & _ & Rap & _).
 assert (S0:savedCount d r (S x) (x/2) (S m-S x)=wideMarker d r m).
 { rewrite Nat.sub_succ. destruct (m-x) eqn:E.
   - replace m with x by lia.
     cbn [savedCount].
     pose proof (proj1 (usable d r x V)) as U.
     destruct (lt_dec (wideMarker d r x) (x/2)) as [L|L];[|lia].
     pose proof (proj1 (first_iff d r x V Rap) (or_introl L)). lia.
   - cbn [savedCount]. replace (S x+n) with m by lia. reflexivity. }
 split;[exact (proj1 (proj2 (usable d r m V)))|].
 unfold afterPasses. rewrite S0. eexists. reflexivity.
Qed.
Local Transparent retryRow.
Lemma odd_rear k C R :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 let m:=finalCall C in
 7<=k -> lin3e548_cut.firstOver k C -> (rowPrice d r x<tollL (dP d))%Z ->
 secondRear k C (retryRow d r x (S m) R).
Proof.
 intros d r x m K F Cheap.
 pose proof (proj1 (final_bounds k C K F)) as J. fold x m in J.
 unfold retryRow,returnedRuns.
 rewrite (proj2 (Nat.ltb_lt x (S m)) ltac:(lia)),(proj2 (Z.ltb_lt _ _) Cheap).
 cbn [andb]. destruct (returnFields d r x) as [[[j G] a] b].
 exact (low_rear k C _ K F Cheap).
Qed.
