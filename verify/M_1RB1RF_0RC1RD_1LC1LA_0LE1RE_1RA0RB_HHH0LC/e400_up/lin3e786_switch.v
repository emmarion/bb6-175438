From BusyCoq Require BB62 TM.
From L3 Require lin3e221_loop lin3e227_upper lin3e41_tow lin3e437_six lin3e548_cut lin3e554_source lin3e565_seed lin3e565_tail lin3e570_row lin3e653_start lin3e668_law lin3e695_turn lin3e716_fields lin3e720_second lin3e729_inner lin3e730_pass lin3e766_view lin3e767_fund lin3e767_resume lin3e774_inside lin3e786_clock lin3e786_odd lin3e786_one lin3e786_rear lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e227_upper lin3e570_row lin3e695_turn.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL.
From L3 Require Import lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e653_start lin3e716_fields.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Open Scope nat_scope.
Local Opaque horizonX finalCall lin3e716_iter.rearAfter.
From L3 Require Import lin3e720_second lin3e729_inner lin3e565_seed lin3e565_tail lin3e767_resume lin3e730_pass lin3e766_view lin3e767_fund lin3e774_inside.
Local Open Scope nat_scope.
Local Opaque initialUpper rowPrice.
From L3 Require Import lin3e786_clock.
Local Open Scope nat_scope.
Local Opaque retryRow afterPaid trainPrice.
From L3 Require Import lin3e786_one lin3e786_odd lin3e786_rear.
Local Open Scope nat_scope.
Definition secondToll k :=
 let d:=secondD k in
 (tollL (dP d)<=?rowPrice d (initialUpper k) (horizonX k))%Z.
Definition secondTest k :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 secondToll k=false ->
 x mod 2=1 \/ (x=S (thirdDate (thirdLength x)) /\ trainPrice d (rowPrice d r x)).
Definition secondOut k C R :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 let b:=S (finalCall C) in
 if secondToll k then secondTail k C (rowBase k R)
 else if x mod 2 =? 1 then retryRow d r x b R
 else afterPaid d r x b (slotFee d r x) R.
Lemma toll_exact k C :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 7<=k -> lin3e548_cut.firstOver k C ->
 (secondToll k=true <-> firstTest d r 1 (S (finalCall C)) x).
Proof.
 intros d r x K F. unfold secondToll,firstTest. rewrite Z.leb_le.
 pose proof (proj1 (final_bounds k C K F)) as J. fold x in J.
 split;[intros A _;exact A|intro A;exact (A ltac:(lia))].
Qed.
Theorem second_switch n C R c :
 let k:=level n in let T:=secondOut k C R in
 7<=k -> lin3e548_cut.firstOver k C -> beforeTwo n R c -> secondTest k ->
 exists dst,c -[tm]->+ dst /\ arrived n C T dst /\ secondRear k C T /\
    (secondToll k=true -> withBase n C (rowBase k R) dst).
Proof.
 intros k T K F Start Guard.
 unfold T,secondOut. destruct (secondToll k) eqn:Pay.
 - destruct (second_base n C R c K F Start (proj1 (toll_exact k C K F) Pay))
     as (dst & Run & Base).
   exists dst. split;[exact Run|]. split;[|split;[|exact (fun _=>Base)]].
   + destruct Base as (U & w & A & _ & _ & Rear). exists U,w. exact (conj A Rear).
   + destruct Base as (U & w & A & _ & Solid & Rear).
     split;[exact Solid|]. unfold secondTail. eexists. reflexivity.
 - specialize (Guard Pay). assert (Cheap:=Pay). unfold secondToll in Cheap. apply Z.leb_gt in Cheap.
   destruct (Nat.eqb_spec (horizonX k mod 2) 1) as [Odd|NotOdd].
   + destruct (odd_arrival n C R c K F Start Odd) as (dst & Run & Out).
     exists dst. split;[exact Run|]. split;[exact Out|].
     split;[exact (odd_rear k C R K F Cheap)|discriminate].
   + destruct Guard as [Odd|[Phase Band]].
     { contradiction. }
     destruct (one_arrival n C R c K F Start Phase Cheap Band) as (dst & Run & Out).
     exists dst. split;[exact Run|]. split;[exact Out|].
     split;[exact (low_rear k C _ K F Cheap)|discriminate].
Qed.
