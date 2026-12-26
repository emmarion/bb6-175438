From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e437_six lin3e548_cut lin3e554_source lin3e570_row lin3e636_ports lin3e650_root lin3e666_tail lin3e668_law lin3e668_wrap lin3e674_clock lin3e676_late lin3e720_land lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt lin3e227_upper.tollL.
From L3 Require Import lin3e636_ports lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e668_wrap lin3e650_root lin3e676_late.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
From L3 Require Import lin3e720_land.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX finalCall.
Local Open Scope nat_scope.
Local Opaque secondD initialUpper rowPrice.
Definition arrived n C B c :=
 let d:=secondD (level n) in
 exists R w,landed n C R w c /\ runsZ (dP d) w R=B.
Definition endClock n C src : visitState :=
 let k:=level n in let d:=secondD k in let m:=finalCall C in
 fun R j t c =>
 if j<=?m then src -[tm]->* c /\ callerState n [] d (initialUpper k) R j t c
 else src -[tm]->+ c /\ arrived n C (runsZ (dP d) t R) c.
Lemma end_flexible n C src :
 flexible (dP (secondD (level n))) (endClock n C src).
Proof.
 intros R j t c T w. unfold endClock. destruct (j<=?finalCall C).
 - intros [Path Start] Eq. exact (conj Path (clock_flexible _ _ _ _ _ _ _ _ _ _ Start Eq)).
 - intros A Eq. rewrite <-Eq. exact A.
Qed.
Lemma end_walking n C src :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 7<=k -> lin3e548_cut.firstOver k C ->
 walkingVisits (dP d) (rowIn d r) (S (finalCall C)) (endClock n C src).
Proof.
 intros k d r K F R j t c w T M. unfold endClock. set (m:=finalCall C) in *.
 rewrite (proj2 (Nat.leb_le j m) ltac:(lia)).
 intros [Path Start] Act. destruct (Nat.leb_spec0 (S j) m) as [L|L].
 - pose proof (proj2 (final_bounds k C K F)) as B.
   assert (A:extended n m C R j t c).
   { unfold extended. rewrite (proj2 (Nat.leb_le j m) ltac:(lia)). exact Start. }
   destruct (extended_walk n m C K F B R j t c w T M A Act) as (dst & Run & At).
   unfold extended in At. rewrite (proj2 (Nat.leb_le _ _) L) in At.
   exists dst. exact (conj Run (conj (evstep_trans _ _ _ _ Path (progress_evstep _ _ _ Run)) At)).
 - assert (j=m) by lia. subst j.
   destruct (last_walk n C R t c w T K F Start Act) as (dst & Run & At).
   exists dst. split;[exact Run|]. split;[exact (evstep_progress_trans _ _ _ _ Path Run)|].
   exists T,w. exact (conj At eq_refl).
Qed.
