From L3 Require lin3e107_cfold lin3e123_tg lin3e206_toll lin3e472_return lin3e502_close lin3e608_fold lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e93_sweep lin3e502_close lin3e472_return lin3e123_tg lin3e206_toll lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e608_fold.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e197_guard.minGap lin3e91_chain.thrD.
Local Open Scope nat_scope.
Local Opaque lin3e573_guard.nextHeight lin3e35_kap.P0K.
Local Open Scope nat_scope.
Local Opaque lin3e476_step.jump_at.
Lemma last_fold m q c r dst s W G n obj len :
 reserve_fits m true q -> Rep s W G -> StepOKC s obj len dst ->
 Nat.odd m=true -> 64<=q -> (1<=c)%Z ->
 (credit m+12*Z.of_nat q+12<=p4 (q-17))%Z ->
 fitsT dst ((K1,0,q,r),c) ->
 exists J,foldGate m true q (mass s W G n len) J (counted m s W G n obj).
Proof.
 intros L A B O Q C Cost Fit. destruct (bare_fit _ _ _ _ _ Q C Fit) as (J & -> & _).
 exists J. exact (toFrozen _ _ _ _ _ _ _ _ _ _ _ L A B O Q C Cost Fit).
Qed.
