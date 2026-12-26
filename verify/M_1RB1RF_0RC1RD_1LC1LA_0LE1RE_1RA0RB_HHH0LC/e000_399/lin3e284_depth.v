From BusyCoq Require Individual62.
From L3 Require lin3e228_loop lin3e255_depth lin3e255_run lin3e259_block lin3e268_sizes lin3e284_flow lin3e284_shelf.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e228_loop lin3e255_depth lin3e255_run lin3e268_sizes lin3e284_shelf lin3e284_flow.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque charges fields lin3e137_cnt.cntA lin3e283_live.DatedInv due.
Theorem join_spans h q :
 0<h -> 0<q -> PaidSpan h -> PaidSpan q -> PaidSpan (h+q).
Proof.
 intros C D H I0 n irr l Rt v x u y a j w A b m s Q top c look ka N d f p ds z B L M V U W R G T.
 destruct (charges_cut h q ka ds (p m) A z Q top G) as [G1 G2].
 assert (W1:window ka (indexAt A Q) (waitingAt A Q) (h-1+look))
    by (eapply window_shrink;[exact W|lia|lia]).
 assert (W2:window ka (indexAt A (Q+h)) (waitingAt A (Q+h)) (q-1+look)).
 { replace (indexAt A (Q+h)) with (indexAt A Q+8*h) by (unfold indexAt,pairsAt;lia).
   replace (waitingAt A (Q+h)) with (waitingAt A Q+2*h) by (unfold waitingAt;lia).
   apply window_tail;[replace (h+(q-1+look)) with (h+q-1+look) by lia;exact W|lia]. }
 rewrite fields_add,Nat.add_assoc. rewrite Nat.add_assoc in R.
 assert (J:2*pairsAt A (Q+h)<=N) by (unfold pairsAt in *;lia).
 destruct (H n irr l Rt v x u y a j w A b m s Q top c look B L M ltac:(lia) U W1 J G1 T)
    as (mid & P & St).
 assert (E:after_due m b s (Q+h)=m).
 { unfold after_due. destruct (Nat.ltb_spec (due m b s) (Q+h));[lia|reflexivity]. }
 rewrite E in St.
 destruct (I0 n irr l Rt v x u y a j w A b m s (Q+h) _ mid look B ltac:(lia)
    (Nat.le_trans _ _ _ M (extra_mono b Q (Q+h) ltac:(lia))) ltac:(lia) U W2 R G2 St)
    as (dst & P' & End).
 exists dst. exact (conj (progress_trans _ _ _ _ P P') End).
Qed.
Theorem all_spans q : 0<q -> PaidSpan q.
Proof.
 induction q as [|q IH];[lia|]. intro H. destruct q as [|q];[exact one_span|].
 exact (join_spans 1 (S q) (le_n _) ltac:(lia) one_span (IH ltac:(lia))).
Qed.
Definition SpanDepthInv depth := PaidSpan (turns depth).
Theorem span_successor depth :
 3<=depth -> SpanDepthInv depth -> SpanDepthInv (S depth).
Proof.
 intros D H. unfold SpanDepthInv. rewrite double_turns by exact D.
 assert (P:0<turns depth) by (unfold turns;pose proof (Nat.pow_nonzero 2 (depth-3) ltac:(lia));lia).
 exact (join_spans _ _ P P H H).
Qed.
