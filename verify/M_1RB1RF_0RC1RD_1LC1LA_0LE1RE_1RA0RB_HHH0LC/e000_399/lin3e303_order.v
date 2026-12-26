From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e228_loop lin3e257_measured lin3e259_block lin3e263_period lin3e264_layout lin3e268_profile lin3e281_clock lin3e283_live lin3e283_request lin3e283_scheme lin3e284_flow lin3e284_period lin3e284_shelf lin3e285_index lin3e287_clock lin3e287_level lin3e287_limit lin3e288_group lin3e288_table lin3e297_offer lin3e298_table lin3e300_group lin3e300_plan lin3e300_table lin3e301_end lin3e303_scalar lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e263_period lin3e264_layout lin3e281_clock lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e285_index lin3e287_limit lin3e288_group lin3e287_clock lin3e287_level lin3e288_table lin3e297_offer.
Import ListNotations.
From L3 Require Import lin3e298_table lin3e20_zone lin3e38_k2 lin3e228_loop lin3e284_flow lin3e300_group lin3e303_scalar lin3e300_table lin3e301_end lin3e300_plan.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque higher fields lin3e227_relay.balanceAt charges history payable_at TowD lin3e34_tr.First lin3e258_scale.fixedClass lin3e287_feed.affine_feed on_time TInv lin3e257_budget.betweenD rows_at scheduled cntA new_offer new_top collision lin3e257_jump.jumpR terminal_input.
Theorem scalar_order n irr l Rt v x u y a j w A b m top c look :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in
 let D:=table_at ka v x u y a j w in let last:=D (S m) in
 let r:=currentR ka A Q in let token:=terminal_input (S m) D z Q r in
 2<=A -> uniform (S (S m)) D ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 enough_weight ka A b m r -> loaded last top ->
 loaded last (new_top last token top) /\
 prices last 1 token top /\
 charges (q-1) ka ds (p m) A z Q top /\
 transfer_test ds z (Q+(q-1)) (currentR ka A (Q+(q-1)))
   (fields (q-1) ka ds (p m) A z Q top)
   (Pnx (dP last)) (new_offer last token top) (new_top last token top).
Proof.
 intros ka N q Q d f p ds z Table last r0 token B G1 V J H Enough Load.
 pose proof (proj2 (level_criterion n irr l Rt v x u y a j w A b m top c J H) Enough) as Fits.
 assert (G0:uniform (S m) Table) by (intros h L;apply G1;lia).
 destruct (G1 (S m) (le_n _)) as [Reg Gates]. destruct H as [X T].
 assert (E:Q=due m b 0+1).
 { unfold Q,q,due,request_time,firstTime. unfold cycle_length.
   pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia)). lia. }
 assert (M:m<=extraCount b Q) by (rewrite E;pose proof (due_capacity m b 0);lia).
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 cbv zeta in D. fold ka d f p in D.
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 pose proof (cycle_dates A b m) as W.
 pose proof (end_collision (S m) (profile d f p) z Q r0 st t top) as C.
 cbv zeta in C. rewrite profile_tail in C. cbn [profile] in C.
 destruct (C D (hres2_K ka K) (proj1 T) Head X W Reg Gates Load Fits) as [Hit Rich].
 split;[exact Rich|].
 pose proof (initial_feed ka v A Q look q K B V) as Feed.
 pose proof (period_order (S m) (profile d f p) z Q r0 (feed ka A Q) top st t) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 destruct (G D (hres2_K ka K) (proj1 T) Head X W G0 Feed Fits Hit) as [Y [Early End]].
 split;[exact Y|]. split;[apply (proj1 (root_charges _ _ _ _ _ _ _ _));exact Early|].
 rewrite <-root_history. exact End.
Qed.
