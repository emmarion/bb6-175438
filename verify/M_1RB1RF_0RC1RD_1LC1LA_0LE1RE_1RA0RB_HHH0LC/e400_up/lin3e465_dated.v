From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_cycle lin3e227_relay lin3e228_loop lin3e255_tick lin3e257_gate lin3e257_measured lin3e258_forecast lin3e258_scale lin3e259_block lin3e263_rule lin3e273_local lin3e283_scheme lin3e300_plan lin3e316_place lin3e316_wide lin3e336_rows lin3e374_dates lin3e38_sz lin3e41_tow lin3e439_turn lin3e443_dated lin3e465_bounds lin3e465_paid lin3e465_two lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_place lin3e273_local lin3e228_loop lin3e223_cycle lin3e227_relay lin3e255_tick lin3e221_loop lin3e259_block lin3e257_measured lin3e258_scale lin3e283_scheme lin3e258_forecast lin3e439_turn lin3e137_cnt lin3e374_dates lin3e263_rule lin3e300_plan lin3e443_dated lin3e465_two lin3e465_paid lin3e465_bounds lin3e336_rows lin3e38_sz.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque scheduled rows_at lin3e299_pay.full_payment TInv lin3e299_pay.reset_rows lin3e443_wide.ready_prefix balanceAt.
Theorem return_paid n irr l Rt v A z Q top c look e r0 base count j :
 let ka:=level n in let d:=lowD ka v in let r:=remB ka irr A Q in let u:=scaleR e r0 in
 2<=A -> fullAt Q=true -> LvD e -> fixedClass e -> wide e ->
 dP e=Pnx (dP d) -> payable d r top -> forecast d r top=u ->
 1<=dP e -> RegSz (dP e) -> residues e -> paid_front e r0 count Rt base ->
 pay_band e r0 count -> pay_band e u j -> 0<j<=count -> place_guard e u j ->
 window ka (indexB irr A Q) (waitB irr A Q) look ->
 2*pairsB irr A (Q+1)<=cntA (S n) irr ->
 DatedBoth n irr l Rt [d] A z Q top c ->
 exists R dst, c -[tm]->+ dst /\ two_rows (dP e) j count R base /\
 DatedBoth n irr l R [d] A z (Q+1) (reset_top d r top) dst.
Proof.
 intros ka d r u B Full L C W Size Pay Out Pos Sz Res Saved Lo Hi J G Win Count [S0 T].
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (D:TowD [d]) by exact (conj (root_ok ka (ka+5) (ka+6) v K) (conj I I)).
 pose proof (schedule_length _ _ _ _ _ S0) as Len.
 fold ka r in S0,T,Len. destruct (rows_at [d] z Q r top) as [|s [|a t]];try discriminate Len.
 destruct (single_reset d s z Q r (dP e) u top S0 Full Size Pay Out) as [Y Next].
 assert (P:pairsB irr A (Q+1)=fourMore (pairsB irr A Q)) by (unfold pairsB,pairsAt,fourMore;lia).
 assert (I1:indexB irr A (Q+1)=nextEight (indexB irr A Q)) by (unfold indexB,indexAt,pairsAt,nextEight;lia).
 assert (T1:waitB irr A (Q+1)=twoExtra (waitB irr A Q)) by (unfold waitB,waitingAt,twoExtra;lia).
 rewrite P in Count.
 destruct (pay_twice e r0 count Rt base j Pos Sz Res L C W Saved J G Lo Hi)
    as (pre & post & rest & Eq & Act & Ready).
 rewrite Eq in T.
 destruct (reply_both n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q)
    l rest (ka+5) (ka+6) v [] s [] c look (dP e) u pre post
    D eq_refl Act Y Win Count T) as [dst [Path End]].
 exists (runsZ (dP e) post rest),dst. refine (conj Path (conj Ready _)).
 refine (enter_both n irr l (runsZ (dP e) post rest) (ka+5) (ka+6) v [] _ A z (Q+1) _ dst D Next _).
 rewrite P,I1,T1. exact End.
Qed.
