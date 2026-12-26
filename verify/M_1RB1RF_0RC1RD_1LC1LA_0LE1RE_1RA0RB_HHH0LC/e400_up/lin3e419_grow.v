From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_k2 lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e227_relay lin3e228_loop lin3e255_tick lin3e258_forecast lin3e259_block lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table lin3e369_depth lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e390_span lin3e258_scale lin3e261_pay lin3e261_birth lin3e273_local lin3e391_column lin3e390_depth lin3e414_grow lin3e38_up lin3e257_budget.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition extended_both h n irr l R ds A z Q v c :=
 exists ss, extended_dates h ds ss z Q v /\
 TowerBoth n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l R ds ss c.
Local Opaque scheduled TInv balanceAt canPay cntA column_input forecast.
Theorem grow_both h (D:nat->ldat) n irr l R a b v e A z Q top c ss j :
 let ka:=level n in let ds:=descriptors h D in let r:=remB ka irr A Q in
 let x:=column_input h D z Q r in
 D 0=root ka a b v -> 2<=A -> TowD (ds++[e]) ->
 window ka (indexB irr A Q) (waitB irr A Q) j -> 2*pairsB irr A (Q+1)<=cntA (S n) irr ->
 scheduled ds ss z Q top -> uniform h D -> appendRow ds e z Q=[e] ->
 column_fits h D z Q r -> delays_ok h z Q ->
 payable (D h) x top -> birthOK (D h) e x top ->
 TowerBoth n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l R ds ss c ->
 exists dst,c -[tm]->+ dst /\
 extended_both h n irr l R (ds++[e]) A z (Q+1) (brief (seedRow e (forecast (D h) x top))) dst.
Proof.
 intros ka ds r x Root B L W J X U Full Fit Del Pay Birth T.
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (Big:TowD (ds++appendRow ds e z Q)) by (rewrite Full;exact L).
 destruct (extra_both _ _ _ _ _ _ _ _ _ e _ _ _ _ Big X T) as [Small Start].
 rewrite Full in Start.
 assert (K:fixedClass (D 0)) by (rewrite Root;exact (hres2_K ka ltac:(unfold ka,level;lia))).
 assert (F:Firstd (D 0) r (rsOf s)) by (rewrite Root;exact (proj2 (proj1 (proj2 T)))).
 assert (Fn:appendRow ds e z Q<>[]) by (rewrite Full;discriminate).
 destruct (grow_column h D z Q r top s t e Small K (proj1 T) F X U Fn Fit Del Pay Birth)
    as (out & Act & Dates).
 assert (P:pairsB irr A (Q+1)=fourMore (pairsB irr A Q)) by (unfold pairsB,pairsAt,fourMore;lia).
 rewrite P in J. unfold ds,descriptors in L,Start. rewrite Root in L,Start,Act.
 destruct (act_both n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l R
   a b v (row_tail h D++[e]) s t out c j L Act W J Start) as (dst & Path & End).
 exists dst. split;[exact Path|]. exists out. split;[exact Dates|].
 destruct (advance_indices irr A Q 1 B) as [I M]. rewrite P,I,M.
 replace (waitB irr A Q+2*1) with (twoExtra (waitB irr A Q)) by (unfold twoExtra;lia).
 unfold ds,descriptors. rewrite Root. exact End.
Qed.
