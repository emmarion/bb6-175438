From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e259_block lin3e264_step lin3e268_profile lin3e257_measured lin3e137_cnt lin3e41_fin lin3e255_depth lin3e264_forecast lin3e273_turn lin3e273_depth lin3e228_loop lin3e277_live lin3e255_run.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ShortBlock q :=
 forall n irr l Rt v x u y a j w A b Q top c look i,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let z:=predict i ka d f p A b Q top in
 i<q -> 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i)<=N -> fees i ka d f p A b Q top ->
 stop_turn ka d f p A b (Q+i) z ->
 compactInv n N l Rt d f p A b Q top c ->
 exists dst, c -[tm]->+ dst /\ stopped_turn n N l Rt d f p A b (Q+i) z dst.
Local Opaque cntA compactInv stop_turn stopped_turn fees.
Lemma first_turn : ShortBlock 1.
Proof.
 intros n irr l Rt v x u y a j w A b Q top c look i ka N d f p z L _ _ _ _ J _ B H.
 subst z. replace i with 0 in * by lia. rewrite Nat.add_0_r in J,B |- *.
 exact (level_stop n irr l Rt v x u y a j w A b Q top c J B H).
Qed.
Local Opaque predict.
Theorem short_compose h q :
 Block h -> ShortBlock h -> ShortBlock q -> ShortBlock (h+q).
Proof.
 intros H F G n irr l Rt v x u y a j w A b Q top c look i ka N d f p z L B C D W J M S0 T.
 destruct (Nat.lt_ge_cases i h) as [Small|Large].
 - exact (F n irr l Rt v x u y a j w A b Q top c look i Small B C D W J M S0 T).
 - subst z. set (t:=i-h). replace i with (h+t) in W,J,M,S0 |- * by (unfold t;lia).
   rewrite predict_add,Nat.add_assoc in S0 |- *. rewrite Nat.add_assoc in J.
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
   destruct (G n irr l Rt v x u y a j w A b (Q+h) _ mid look t ltac:(unfold t;lia)
      B ltac:(lia) D W2 J M2 S0 I0) as (dst & Short & End).
   exists dst. exact (conj (progress_trans _ _ _ _ Run Short) End).
Qed.
Definition StopDepthInv depth := MixedDepthInv depth /\ ShortBlock (turns depth).
Theorem stop_successor depth :
 3<=depth -> StopDepthInv depth -> StopDepthInv (S depth).
Proof.
 intros D [B H]. split;[exact (mixed_successor depth D B)|].
 rewrite double_turns by exact D. exact (short_compose _ _ B H H).
Qed.
Theorem stop_induction depth : 3<=depth -> StopDepthInv depth.
Proof.
 intro D. induction D;[exact (conj single_block first_turn)|apply stop_successor;assumption].
Qed.
