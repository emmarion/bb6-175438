From L3 Require lin3e20_zone lin3e257_budget lin3e323_base lin3e34_tr lin3e41_tow lin3e437_six lin3e551_read lin3e554_source lin3e558_quiet lin3e569_track lin3e653_start lin3e675_close lin3e716_rear lin3e720_second lin3e729_caller.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e323_base.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_rear lin3e437_six lin3e554_source lin3e558_quiet lin3e551_read lin3e569_track lin3e653_start lin3e675_close.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter.
From L3 Require Import lin3e257_budget lin3e729_caller lin3e720_second.
Local Open Scope nat_scope.
Local Opaque returnFields.
Definition slotRuns P (v:fields) T :=
 let '(_,G,a,b):=v in trailRuns [G] (runsA P a (runsB P b T)).
Definition oldSlots d r u T := slotRuns (dP d) (returnFields d r u) T.
Theorem keep_slots d r u R z w :
 returnedRow d r u z w ->
 kept d r u (u/2) R z (oldSlots d r u (runsZ (Pnx (dP d)) w R)).
Proof.
 intros (P & V & T).
 pose proof (proj1 (whole_prefix _ _ _ _ R P)) as I.
 destruct (ledger_shape _ _ _ _ _ _ (proj1 P)) as (G & a & b & t & Eq & F).
 subst z. cbn [tl] in T. subst w. rewrite visible_row in V.
 split;[exact I|]. unfold oldSlots. rewrite <-V. cbn [slotRuns runsZ lvOf]. rewrite split_trail. reflexivity.
Qed.
Lemma slot_start k R z w :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 returnedRow d r x z w ->
 startTwo k (oldSlots d r x (runsZ (Pnx (dP d)) w R)).
Proof.
 intros d r x ((P & S0) & V & T).
 destruct (ledger_shape _ _ _ _ _ _ P) as (G & a & b & t & Eq & F).
 subst z. cbn [tl] in T. subst w. rewrite visible_row in V.
 exists G,a,b,(runsZ (Pnx (dP d)) t R). split;[exact F|]. split.
 - apply lin3e558_quiet.read_stock. apply lin3e558_quiet.read_stock in S0. exact S0.
 - unfold oldSlots. rewrite <-V. reflexivity.
Qed.
