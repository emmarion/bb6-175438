From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e227_upper lin3e41_tow lin3e437_six lin3e548_cut lin3e554_source lin3e565_seed lin3e565_tail lin3e570_row lin3e653_start lin3e668_law lin3e729_inner lin3e767_fund lin3e767_resume lin3e774_inside lin3e774_single lin3e786_clock lin3e786_ready lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e227_upper lin3e570_row.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL.
From L3 Require Import lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e653_start.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Open Scope nat_scope.
Local Opaque horizonX finalCall lin3e716_iter.rearAfter.
From L3 Require Import lin3e729_inner lin3e565_seed lin3e565_tail lin3e767_resume lin3e767_fund lin3e774_inside lin3e774_single.
Local Open Scope nat_scope.
Local Opaque initialUpper rowPrice.
From L3 Require Import lin3e786_clock lin3e786_ready.
Local Open Scope nat_scope.
Local Opaque afterPaid trainPrice.
Theorem one_arrival n C R c :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let y:=rowPrice d r x in
 7<=k -> lin3e548_cut.firstOver k C -> beforeTwo n R c ->
 x=S (thirdDate (thirdLength x)) -> (y<tollL (dP d))%Z -> trainPrice d y ->
 exists dst,c -[tm]->+ dst /\ arrived n C (afterPaid d r x (S m) (slotFee d r x) R) dst.
Proof.
 intros k d r m x y K F (z & Start & Pres & View & Tail) Phase Cheap Band.
 pose proof (proj1 (final_bounds k C K F)) as J. fold m x in J.
 pose proof (computed_second k K) as X. fold x in X.
 destruct (second_ready k x m K X J) as [Stop Ready].
 assert (Price:(dM d<y<tollL (dP d))%Z).
 { split;[destruct (proj1 (proj2 Stop));[lia|assumption]|exact Cheap]. }
 assert (Begin:endClock n C c R x z c).
 { unfold endClock. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 fold k d r x in View. rewrite (phase_one d r x Phase) in View.
 destruct (train_single _ d r 1 x (S m) z R c _ _ (end_flexible _ _ _) (end_walking _ _ _ K F)
    ltac:(lia) Ready Price Band (second_room k x K X Phase Band) Begin Pres View) as (dst & _ & Out).
 rewrite Tail in Out. unfold endClock in Out. fold m in Out.
 rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. exists dst. exact Out.
Qed.
