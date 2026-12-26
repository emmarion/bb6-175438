From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e259_block lin3e304_criterion lin3e284_period lin3e305_window lin3e221_loop lin3e137_cnt lin3e305_chunks.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition long_enough A b m J look :=
 (152*J+49)*4^(S m)+3*A+20*b<=35*look+3.
Lemma look_budget A b m J look :
 0<J -> long_enough A b m J look ->
 3<=look /\ J*cycle_length m+2<=look /\ linear_room A b m J (look-1).
Proof.
 unfold long_enough,linear_room,cycle_length. rewrite (Nat.pow_succ_r' 4 (S m)).
 pose proof (Nat.pow_nonzero 4 (S m) ltac:(lia)). intros U B.
 assert (4<=4^S m) by (rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 4 m ltac:(lia));lia).
 split;[nia|]. split;nia.
Qed.
Local Opaque level cntA currentR.
Theorem after_window n irr A b m Q look i J :
 let ka:=level n in let T:=16*b+cycle_length m in let t:=cycle_length m in
 3<=ka -> 2<=A -> Q+i+1=T ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 0<J -> long_enough A b m J look ->
 periods_fit ka A b m (currentR ka A T) J /\
 2*pairsAt A (T+J*t)<=cntA (S n) irr /\
 2*pairsAt A (T+t)<=cntA (S n) irr /\
 2<=look-t /\ window ka (indexAt A T) (waitingAt A T) (t-1+(look-t)).
Proof.
 intros ka T t K B D W P L.
 destruct (look_budget _ _ _ _ _ P L) as (U & N & G). fold t in N.
 pose proof (forward_window A Q i look ka B W U) as V. rewrite D in V.
 assert (F:0<t) by (unfold t,cycle_length;pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia));lia).
 split;[exact (window_periods ka A b m J (look-1) T K V G)|].
 split;[eapply window_chunks;[exact V|lia]|].
 split;[eapply window_chunks;[exact V|nia]|].
 split;[nia|]. replace (t-1+(look-t)) with (look-1) by nia. exact V.
Qed.
