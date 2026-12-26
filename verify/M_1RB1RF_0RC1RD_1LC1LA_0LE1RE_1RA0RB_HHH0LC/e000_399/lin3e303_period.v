From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e227_upper lin3e228_loop lin3e255_run lin3e255_stride lin3e257_measured lin3e259_block lin3e261_birth lin3e263_period lin3e264_layout lin3e268_profile lin3e281_clock lin3e283_live lin3e283_request lin3e284_depth lin3e284_period lin3e284_shelf lin3e287_level lin3e288_group lin3e288_table lin3e297_offer lin3e298_next lin3e298_table lin3e299_loose lin3e300_group lin3e300_turn lin3e303_order lin3e303_scalar lin3e41_fin lin3e41_tow lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e261_birth lin3e259_block lin3e221_loop lin3e263_period lin3e264_layout lin3e255_run lin3e255_stride lin3e281_clock lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e288_group lin3e287_level lin3e288_table lin3e297_offer.
Import ListNotations.
From L3 Require Import lin3e298_table lin3e298_next lin3e20_zone lin3e227_upper lin3e299_loose lin3e228_loop lin3e284_depth lin3e300_group lin3e303_scalar lin3e303_order lin3e300_turn.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque higher lin3e284_flow.fields lin3e284_flow.charges cntA new_top terminal_input new_offer DatedInv lin3e287_limit.collision lin3e257_jump.jumpR exception lin3e300_plan.transfer_test.
Theorem scalar_period n irr l Rt v x u y a j w A b m top span c look :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in
 let D:=table_at ka v x u y a j w in let last:=D (S m) in
 let r:=currentR ka A Q in let token:=terminal_input (S m) D z Q r in
 let P:=Pnx (dP last) in let offer:=new_offer last token top in
 let post:=new_top last token top in
 2<=A -> uniform (S (S m)) D -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A (Q+q)<=N -> DatedInv n N l Rt ds A z Q top c ->
 exception ka v x u y a j w A b m top span ->
 enough_weight ka A b m r -> loaded last top ->
 loaded last post /\
 2*pairsAt A (Q+q)=2*pairsAt A Q+2^cycle_depth m /\
 (4100<=offer-tollL P)%Z /\
 (forall e,dP e=P -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l (runsZ P [loose P offer] Rt) ds A z (Q+q) post dst.
Proof.
 intros ka N q Q d f p ds z D last r token P offer post B G U W J H E High Hit.
 assert (Pos:4<=q).
 { unfold q,cycle_length. rewrite (Nat.pow_succ_r' 4 (S m)).
   pose proof (Nat.pow_nonzero 4 (S m) ltac:(lia)). lia. }
 assert (L:Q=due m b 0+1) by (unfold Q,due,request_time,firstTime;unfold q,cycle_length in *;lia).
 assert (M:m<=extraCount b Q) by (rewrite L;pose proof (due_capacity m b 0);lia).
 assert (K:Q+(q-1)=due m b 1).
 { unfold due,request_time,firstTime. unfold Q,q,cycle_length in *. lia. }
 assert (J0:2*pairsAt A Q<=N) by (clear - J;unfold pairsAt in *;lia).
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J0) as S0.
 destruct (scalar_order n irr l Rt v x u y a j w A b m top c look B G W J0 H High Hit)
   as (Rich & Y & Early & Plan). split;[exact Rich|].
 assert (W1:window ka (indexAt A Q) (waitingAt A Q) (q-1-1+look))
    by (eapply window_shrink;[exact W|lia|lia]).
 assert (W2:window ka (indexAt A (Q+(q-1))) (waitingAt A (Q+(q-1))) look).
 { replace (indexAt A (Q+(q-1))) with (indexAt A Q+8*(q-1)) by (unfold indexAt,pairsAt;lia).
   replace (waitingAt A (Q+(q-1))) with (waitingAt A Q+2*(q-1)) by (unfold waitingAt;lia).
   apply window_tail;assumption. }
 assert (J1:2*pairsAt A (Q+(q-1))<=N) by (clear - J;unfold pairsAt in *;lia).
 destruct (all_spans (q-1) ltac:(lia) n irr l Rt v x u y a j w A b m 1 Q top c look B
    ltac:(unfold Q;lia) M ltac:(lia) U W1 J1 Early H) as (mid & Path & T).
 assert (Eq:after_due m b 1 (Q+(q-1))=m).
 { unfold after_due. rewrite K,Nat.ltb_irrefl. reflexivity. }
 rewrite Eq in T.
 assert (Next:Q+q=Q+(q-1)+1) by lia.
 split.
 - rewrite <-chunks_at_depth by (unfold cycle_depth;lia). rewrite period_turns. unfold pairsAt,q. lia.
 - rewrite Next in J |- *.
   destruct (dated_place n N l Rt v x u y a j w A b m top span mid look _ post
      B E Y S0 Plan W2 J T) as (Paid & Reject & dst & Run & End).
   split;[exact Paid|]. split;[exact Reject|]. exists dst.
   exact (conj (progress_trans _ _ _ _ Path Run) End).
Qed.
