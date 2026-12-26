From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_cycle lin3e227_relay lin3e227_upper lin3e228_loop lin3e257_measured lin3e258_scale lin3e259_block lin3e261_birth lin3e268_profile lin3e283_live lin3e283_request lin3e283_scheme lin3e284_period lin3e284_shelf lin3e287_level lin3e287_limit lin3e297_offer lin3e298_next lin3e298_table lin3e299_branch lin3e299_loose lin3e300_plan lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up lin3e261_birth lin3e258_scale lin3e259_block lin3e221_loop lin3e227_relay lin3e283_scheme lin3e283_live lin3e268_profile lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_limit lin3e287_level lin3e297_offer.
Import ListNotations.
From L3 Require Import lin3e298_table lin3e298_next lin3e20_zone lin3e227_upper lin3e299_loose lin3e38_k2 lin3e228_loop lin3e223_cycle lin3e299_branch lin3e300_plan lin3e283_request.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque TInv rows_at scheduled higher balanceAt transfer_test terminal_input new_offer lin3e299_pay.reset_rows.
Theorem dated_place n N l Rt v x u y a j w A b m top span c look final post :
 let ka:=level n in let q:=cycle_length m in let Q:=16*b+q in let T:=Q+(q-1) in
 let D:=table_at ka v x u y a j w in let d:=D (S m) in let P:=Pnx (dP d) in
 let mode:=delayed A b m 1 in let r:=terminal_input (S m) D mode Q (currentR ka A Q) in
 let offer:=new_offer d r top in
 let ds:=shelf (lowD ka v) (d3K ka x u y) (higher ka a j w) m in
 2<=A -> exception ka v x u y a j w A b m top span -> prices d 1 r top ->
 TowD ds -> transfer_test ds mode T (currentR ka A T) final P offer post ->
 window ka (indexAt A T) (waitingAt A T) look -> 2*pairsAt A (T+1)<=N ->
 DatedInv n N l Rt ds A mode T final c ->
 (4100<=offer-tollL P)%Z /\
 (forall e,dP e=P -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l (runsZ P [loose P offer] Rt) ds A mode (T+1) post dst.
Proof.
 intros ka q Q T D d P mode r offer ds A2 E Y L Plan W J [X H].
 assert (K:fixedClass (lowD ka v)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 assert (B:pairsAt A (T+1)=fourMore (pairsAt A T)) by (unfold pairsAt,fourMore;lia).
 assert (I1:indexAt A (T+1)=nextEight (indexAt A T)) by (unfold indexAt,pairsAt,nextEight;lia).
 assert (T1:waitingAt A (T+1)=twoExtra (waitingAt A T)) by (unfold waitingAt,twoExtra;lia).
 rewrite B in J. fold ka in X,H.
 set (ss:=rows_at ds mode T (currentR ka A T) final) in *.
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 H)))|].
 assert (F:Firstd (lowD ka v) (currentR ka A T) (rsOf s)) by exact (proj2 (proj1 (proj2 H))).
 set (tail:=d3K ka x u y::map (higher ka a j w) (seq 0 m)).
 destruct (scheduled_reset (lowD ka v) tail mode T (currentR ka A T) final s t P offer post
    L K (proj1 H) F X Plan) as [Paid Next].
 destruct (intermediate_turn n N (pairsAt A T) (indexAt A T) (waitingAt A T)
   l Rt v x u y a j w A b m top span s t c look E Y L Paid W J H)
   as (U & Reject & dst & Run & V).
 split;[exact U|]. split;[exact Reject|]. exists dst. split;[exact Run|].
 refine (enter_dated n N l _ (ka+5) (ka+6) v tail _ A mode (T+1) post dst L Next _).
 rewrite B,I1,T1. exact V.
Qed.
