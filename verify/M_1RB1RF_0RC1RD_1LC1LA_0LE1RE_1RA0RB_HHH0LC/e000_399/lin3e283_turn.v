From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e223_cycle lin3e227_relay lin3e228_loop lin3e255_tick lin3e258_scale lin3e259_block lin3e273_relay lin3e283_action lin3e283_live lin3e283_scheme lin3e283_test lin3e38_k2 lin3e38_up lin3e41_tow lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e255_tick.
Import ListNotations.
From L3 Require Import lin3e258_scale lin3e259_block lin3e223_cycle lin3e221_loop lin3e228_loop lin3e227_relay lin3e38_k2 lin3e273_relay lin3e283_scheme lin3e283_test lin3e283_action lin3e283_live.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rows_at scheduled TInv lin3e228_free.Aligned balanceAt appendRow canPay newFields.
Theorem dated_turn n N l Rt a b w tail e A mode Q top c j :
 let ka:=level n in let ds:=root ka a b w::tail in
 let r:=currentR ka A Q in let larger:=ds++appendRow ds e mode Q in
 2<=A -> TowD larger -> window ka (indexAt A Q) (waitingAt A Q) j ->
 2*pairsAt A (Q+1)<=N -> canPay ds e mode Q r top ->
 DatedInv n N l Rt ds A mode Q top c ->
 2*pairsAt A (Q+1)=2*pairsAt A Q+8 /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt larger A mode (Q+1) (newFields ds e mode Q r top) dst.
Proof.
 intros ka ds r larger B D W J C H.
 assert (K:fixedClass (root ka a b w)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 assert (P:pairsAt A (Q+1)=fourMore (pairsAt A Q)) by (unfold pairsAt,fourMore;lia).
 assert (I1:indexAt A (Q+1)=nextEight (indexAt A Q)) by (unfold indexAt,pairsAt,nextEight;lia).
 assert (T1:waitingAt A (Q+1)=twoExtra (waitingAt A Q)) by (unfold waitingAt,twoExtra;lia).
 split;[unfold pairsAt;lia|]. rewrite P in J.
 unfold DatedInv in H. fold ka r in H.
 set (ss:=rows_at ds mode Q r top) in H. destruct H as (X & U).
 destruct (extra_dated _ _ _ _ _ _ _ ds ss e mode Q top _ D X U) as (D0 & V).
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 assert (F:Firstd (root ka a b w) r (rsOf s)) by exact (proj2 (proj1 (proj2 U))).
 destruct (scheduled_action (root ka a b w) tail e mode Q r top s t D0 K (proj1 U) F X C)
    as (out & Y & Z0).
 destruct (base_action n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt
    a b w (tail++appendRow ds e mode Q) s t out c j D Y W J V) as (dst & Path & R).
 exists dst. split;[exact Path|].
 refine (enter_dated n N l Rt a b w (tail++appendRow ds e mode Q) out A mode (Q+1) _ dst D Z0 _).
 rewrite P,I1,T1. exact R.
Qed.
