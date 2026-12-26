From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e437_six lin3e548_cut lin3e550_first lin3e554_source lin3e653_start lin3e668_law lin3e729_inner lin3e766_view lin3e786_clock lin3e786_ready lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e653_start.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Open Scope nat_scope.
Local Opaque horizonX finalCall lin3e716_iter.rearAfter.
From L3 Require Import lin3e729_inner lin3e550_first lin3e766_view.
Local Open Scope nat_scope.
Local Opaque initialUpper lin3e570_row.rowPrice.
From L3 Require Import lin3e786_clock lin3e786_ready.
Local Open Scope nat_scope.
Local Opaque retryRow lin3e774_inside.trainPrice.
Theorem odd_arrival n C R c :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in
 7<=k -> lin3e548_cut.firstOver k C -> beforeTwo n R c ->
 x mod 2=1 ->
 exists dst,c -[tm]->+ dst /\ arrived n C (retryRow d r x (S m) R) dst.
Proof.
 intros k d r m x K F (z & Start & Row) Odd.
 pose proof (proj1 (final_bounds k C K F)) as J. fold m x in J.
 pose proof (computed_second k K) as X. fold x in X.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 destruct (second_ready k x m K X J) as [Stop Ready].
 assert (Begin:endClock n C c R x z c).
 { unfold endClock. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 destruct (retry_row _ d r 1 x (S m) R z c [] (end_flexible _ _ _) (end_walking _ _ _ K F)
   ltac:(lia) Stop Ready (fun _=>or_introl Odd) Begin Row) as (dst & _ & Out).
 unfold endClock in Out. fold m in Out.
 rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. exists dst. exact Out.
Qed.
