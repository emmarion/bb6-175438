From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e259_block lin3e273_action lin3e221_loop lin3e228_loop lin3e264_layout lin3e264_step lin3e264_forecast lin3e273_relay lin3e257_measured lin3e268_profile lin3e137_cnt lin3e270_complete.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fees q ka d f p A b Q top :=
 forall i,i<q ->
 let j:=Q+i in
 permitted (layout d f p b j) (p (extraCount b j)) (established A 1 b) j
    (currentR ka A j) (predict i ka d f p A b Q top).
Local Opaque predict permitted.
Lemma split_fees h q ka d f p A b Q top :
 fees (h+q) ka d f p A b Q top ->
 fees h ka d f p A b Q top /\
 fees q ka d f p A b (Q+h) (predict h ka d f p A b Q top).
Proof.
 intro H. split;intros i L.
 - apply H. lia.
 - specialize (H (h+i) ltac:(lia)). cbv zeta in H |- *.
   rewrite predict_add,Nat.add_assoc in H. exact H.
Qed.
Local Transparent predict.
Local Opaque cntA higher.
Lemma paid_turn n irr l Rt v x u y a j w A b Q top c look :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 2<=A -> 16*b<=Q -> window ka (indexAt A Q) (waitingAt A Q) look ->
 2*pairsAt A (Q+1)<=N -> fees 1 ka d f p A b Q top ->
 compactInv n N l Rt d f p A b Q top c ->
 exists dst, c -[tm]->+ dst /\
 compactInv n N l Rt d f p A b (Q+1) (predict 1 ka d f p A b Q top) dst.
Proof.
 intros ka N d f p B S0 W J G H.
 pose proof (level_profile (S n) irr (Q+1) A b a j w v x u y J) as D.
 cbv zeta in D. replace (S n+3) with ka in D by (unfold ka,level;lia).
 fold d f p in D.
 pose proof (layout_next d f p A b Q S0) as E. rewrite <-E in D.
 specialize (G 0 (le_n 1)). cbv zeta in G. rewrite Nat.add_0_r in G.
 destruct (live_action n N l Rt (ka+5) (ka+6) v (f::map p (seq 0 (extraCount b Q)))
   (p (extraCount b Q)) A 1 b Q top c look B D W J G H) as (_ & dst & U & M).
 exists dst. split;[exact U|]. unfold compactInv. rewrite <-E. exact M.
Qed.
