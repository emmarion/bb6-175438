From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow lin3e38_k2 lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e227_relay lin3e228_loop lin3e255_tick lin3e255_run lin3e259_block lin3e283_scheme lin3e283_test lin3e283_action lin3e285_index lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e390_span.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rows_at scheduled TInv balanceAt canPay newFields history cntA.
Lemma paid_step n irr l R a b v tail e A z Q top c j :
 let ka:=level n in let d:=root ka a b v in let ds:=d::tail in
 let r:=remB ka irr A Q in
 2<=A -> TowD ds -> window ka (indexB irr A Q) (waitB irr A Q) j ->
 2*pairsB irr A (Q+1)<=cntA (S n) irr ->
 appendRow ds e z Q=[] -> canPay ds e z Q r top ->
 DatedBoth n irr l R ds A z Q top c ->
 exists dst, c -[tm]->+ dst /\
 DatedBoth n irr l R ds A z (Q+1) (newFields ds e z Q r top) dst.
Proof.
 intros ka d ds r B D W J E C (X & T).
 fold ka r in X,T.
 set (ss:=rows_at ds z Q r top) in *.
 destruct ss as [|s u];[exact (False_rect _ (proj1 (proj2 T)))|].
 pose proof (hres2_K ka ltac:(unfold ka,level;lia)) as K.
 assert (F:Firstd d r (rsOf s)) by exact (proj2 (proj1 (proj2 T))).
 destruct (scheduled_action d tail e z Q r top s u D K (proj1 T) F X C)
    as (out & Y & U).
 change (appendRow (d::tail) e z Q=[]) in E. rewrite E,app_nil_r in Y,U.
 assert (P:pairsB irr A (Q+1)=fourMore (pairsB irr A Q)) by (unfold pairsB,pairsAt,fourMore;lia).
 rewrite P in J.
 destruct (act_both n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l R
   a b v tail s u out c j D Y W J T) as (dst & Path & End).
 exists dst. split;[exact Path|].
 refine (enter_both n irr l R a b v tail out A z (Q+1) _ dst D U _).
 destruct (advance_indices irr A Q 1 B) as [I L]. rewrite P,I,L.
 replace (waitB irr A Q+2*1) with (twoExtra (waitB irr A Q)) by (unfold twoExtra;lia).
 exact End.
Qed.
Theorem paid_span n irr l R a b v tail e A z Q top c j q src :
 let ka:=level n in let ds:=root ka a b v::tail in let f:=feedB ka irr A Q in
 2<=A -> TowD ds -> 2<=j -> window ka (indexB irr A Q) (waitB irr A Q) (q-1+j) ->
 2*pairsB irr A (Q+q)<=cntA (S n) irr ->
 (forall i,i<q -> appendRow ds e z (Q+i)=[]) ->
 payable_at q ds e z Q f top ->
 src -[tm]->+ c -> DatedBoth n irr l R ds A z Q top c ->
 exists dst, src -[tm]->+ dst /\
 DatedBoth n irr l R ds A z (Q+q) (history q ds e z Q f top) dst.
Proof.
 intros ka ds f B D L W J E C Path T.
 assert (H:forall p,p<=q -> exists dst,src -[tm]->+ dst /\
   DatedBoth n irr l R ds A z (Q+p) (history p ds e z Q f top) dst).
 { induction p as [|p IH];intro U.
   - rewrite Nat.add_0_r. exists c. exact (conj Path T).
   - destruct (IH ltac:(lia)) as (mid & Run & V).
     assert (W0:window ka (indexB irr A (Q+p)) (waitB irr A (Q+p)) j).
     { destruct (advance_indices irr A Q p B) as [I G]. rewrite I,G.
       apply window_tail;[exact (window_shrink _ _ _ _ (p+j) W ltac:(lia) ltac:(lia))|exact L]. }
     assert (Count:2*pairsB irr A (Q+p+1)<=cntA (S n) irr) by (unfold pairsB,pairsAt in *;lia).
     destruct (paid_step n irr l R a b v tail e A z (Q+p) _ mid j
       B D W0 Count (E p U) (C p U) V) as (dst & Step & End).
     exists dst. split;[exact (progress_trans _ _ _ _ Run Step)|].
     replace (Q+S p) with (Q+p+1) by lia. exact End. }
 exact (H q (le_n q)).
Qed.
