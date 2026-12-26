From BusyCoq Require TM.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_live lin3e255_depth lin3e259_block lin3e264_layout lin3e268_profile lin3e273_turn lin3e279_suffix.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e279_rows lin3e137_cnt lin3e228_loop lin3e264_step lin3e41_fin lin3e280_walk lin3e255_run lin3e257_measured lin3e273_depth lin3e221_loop lin3e277_block lin3e264_forecast lin3e279_law lin3e263_live lin3e281_clear lin3e282_turn.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition RejoinBlock q :=
 forall n irr l Rt w0 x u y a j w A b Q top c look i span gap v,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka w0 in let f:=d3K ka x u y in let p:=higher ka a j w in
 let z:=predict i ka d f p A b Q top in
 i<q -> 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> fees i ka d f p A b Q top ->
 stop_turn ka d f p A b (Q+i) z ->
 compactInv n N l Rt d f p A b Q top c ->
 train_room (child_size (layout d f p b (Q+i))) span gap v ->
 den Rt 0inf=train_suffix span gap v ->
 exists token R dst, let ds:=layout d f p b (Q+i) in
   residue ds span v R /\ (2<=token)%N /\ c -[tm]->+ dst /\
   LiveInv n N l R ds A 1 b (Q+i+1) (empty_top z token) dst.
Local Opaque compactInv predict stopped_turn fees stop_turn cntA train_room LiveInv.
Lemma rejoin_one : RejoinBlock 1.
Proof.
 intros n irr l Rt w0 x u y a j w A b Q top c look i span gap v ka N d f p z
    I0 B L W V J F T H R E.
 subst z. replace i with 0 in * by lia. rewrite Nat.add_0_r in J,T,R |- *.
 assert (Bound:2*pairsAt A Q<=N) by (clear - J;unfold pairsAt in *;lia).
 destruct (level_stop n irr l Rt w0 x u y a j w A b Q top c Bound T H)
   as (odd & Run & Stop).
 destruct (turn_send n N l Rt d f p A b Q top span gap v odd R E Stop)
   as (send & Move & Sent).
 destruct (turn_rejoin n irr l Rt w0 x u y a j w A b Q top span gap v send c look
   B R V J T H Sent) as (token & right & dst & Z0 & G & Walk & End).
 exists token,right,dst. split;[exact Z0|]. split;[exact G|].
 exact (conj (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run Move) Walk) End).
Qed.
Theorem rejoin_compose h q :
 Block h -> RejoinBlock h -> RejoinBlock q -> RejoinBlock (h+q).
Proof.
 intros H F G n irr l Rt v x u y a j w A b Q top c look i span gap V ka N d f p z L B C D W J M S0 T R E.
 destruct (Nat.lt_ge_cases i h) as [Small|Large].
 - exact (F n irr l Rt v x u y a j w A b Q top c look i span gap V Small B C D W J M S0 T R E).
 - subst z. set (t:=i-h). replace i with (h+t) in W,J,M,S0,R |- * by (unfold t;lia).
   rewrite predict_add,Nat.add_assoc in S0 |- *. rewrite Nat.add_assoc in J,R.
   destruct (split_fees h t ka d f p A b Q top M) as [M1 M2].
   assert (W1:window ka (indexAt A Q) (waitingAt A Q) (h-1+look))
     by (eapply window_shrink;[exact W|lia|lia]).
   assert (J1:2*pairsAt A (Q+h)<=N) by (unfold pairsAt in *;lia).
   destruct (H n irr l Rt v x u y a j w A b Q top c look B C D W1 J1 M1 T)
      as (mid & Run & I0).
   assert (W2:window ka (indexAt A (Q+h)) (waitingAt A (Q+h)) (t+look)).
   { replace (indexAt A (Q+h)) with (indexAt A Q+8*h) by (unfold indexAt,pairsAt;lia).
     replace (waitingAt A (Q+h)) with (waitingAt A Q+2*h) by (unfold waitingAt;lia).
     apply window_tail;[rewrite Nat.add_assoc;exact W|lia]. }
   destruct (G n irr l Rt v x u y a j w A b (Q+h) _ mid look t span gap V ltac:(unfold t;lia)
      B ltac:(lia) D W2 J M2 S0 I0 R E) as (token & right & dst & Z0 & Ge & Short & End).
   exists token,right,dst. split;[exact Z0|]. split;[exact Ge|]. exact (conj (progress_trans _ _ _ _ Run Short) End).
Qed.
Definition RejoinDepthInv depth := StopDepthInv depth /\ RejoinBlock (turns depth).
Theorem rejoin_successor depth :
 3<=depth -> RejoinDepthInv depth -> RejoinDepthInv (S depth).
Proof.
 intros D [B H]. split;[exact (stop_successor depth D B)|].
 rewrite double_turns by exact D. exact (rejoin_compose _ _ (proj1 B) H H).
Qed.
Theorem rejoin_induction depth : 3<=depth -> RejoinDepthInv depth.
Proof.
 intro D. induction D;[exact (conj (stop_induction 3 (le_n _)) rejoin_one)|apply rejoin_successor;assumption].
Qed.
