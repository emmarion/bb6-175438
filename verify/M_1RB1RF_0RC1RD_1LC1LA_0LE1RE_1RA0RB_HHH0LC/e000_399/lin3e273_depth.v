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
From L3 Require Import lin3e259_block lin3e221_loop lin3e228_loop lin3e264_step lin3e255_depth lin3e255_run lin3e264_forecast lin3e257_measured lin3e268_profile lin3e137_cnt lin3e273_turn.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Block q :=
 forall n irr l Rt v x u y a j w A b Q top c look,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A (Q+q)<=N -> fees q ka d f p A b Q top ->
 compactInv n N l Rt d f p A b Q top c ->
 exists dst, c -[tm]->+ dst /\
 compactInv n N l Rt d f p A b (Q+q) (predict q ka d f p A b Q top) dst.
Lemma single_block : Block 1.
Proof.
 intros n irr l Rt v x u y a j w A b Q top c look ka N d f p B L _.
 exact (paid_turn n irr l Rt v x u y a j w A b Q top c look B L).
Qed.
Local Opaque fees predict cntA compactInv.
Theorem compose_blocks h q :
 0<h -> 0<q -> Block h -> Block q -> Block (h+q).
Proof.
 intros C D H I0 n irr l Rt v x u y a j w A b Q top c look ka N d f p B L U W R G T.
 destruct (split_fees h q ka d f p A b Q top G) as [G1 G2].
 assert (W1:window ka (indexAt A Q) (waitingAt A Q) (h-1+look))
    by (eapply window_shrink;[exact W|lia|lia]).
 assert (W2:window ka (indexAt A (Q+h)) (waitingAt A (Q+h)) (q-1+look)).
 { replace (indexAt A (Q+h)) with (indexAt A Q+8*h) by (unfold indexAt,pairsAt;lia).
   replace (waitingAt A (Q+h)) with (waitingAt A Q+2*h) by (unfold waitingAt;lia).
   apply window_tail;[replace (h+(q-1+look)) with (h+q-1+look) by lia;exact W|lia]. }
 rewrite predict_add,Nat.add_assoc. rewrite Nat.add_assoc in R.
 assert (J:2*pairsAt A (Q+h)<=N) by (unfold pairsAt in *;lia).
 destruct (H n irr l Rt v x u y a j w A b Q top c look B L U W1 J G1 T)
    as (mid & P & St).
 destruct (I0 n irr l Rt v x u y a j w A b (Q+h) _ mid look B ltac:(lia) U W2 R G2 St)
    as (dst & P' & End).
 exists dst. exact (conj (progress_trans _ _ _ _ P P') End).
Qed.
Theorem all_blocks q : 0<q -> Block q.
Proof.
 induction q as [|q IH];[lia|]. intro H. destruct q as [|q];[exact single_block|].
 exact (compose_blocks 1 (S q) (le_n _) ltac:(lia) single_block (IH ltac:(lia))).
Qed.
Definition MixedDepthInv depth := Block (turns depth).
Theorem mixed_successor depth :
 3<=depth -> MixedDepthInv depth -> MixedDepthInv (S depth).
Proof.
 intros D H. unfold MixedDepthInv. rewrite double_turns by exact D.
 assert (P:0<turns depth) by (unfold turns;pose proof (Nat.pow_nonzero 2 (depth-3) ltac:(lia));lia).
 exact (compose_blocks _ _ P P H H).
Qed.
