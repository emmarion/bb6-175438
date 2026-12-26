From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e257_measured lin3e259_block lin3e268_profile lin3e283_live lin3e283_request lin3e283_test lin3e284_flow lin3e284_period lin3e284_shelf lin3e287_level lin3e288_table lin3e289_level lin3e307_dates lin3e310_payment lin3e312_block lin3e312_cycle lin3e312_dates lin3e312_root lin3e41_fin.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e259_block lin3e221_loop lin3e283_test lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_level lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e228_loop lin3e284_flow lin3e310_payment lin3e307_dates lin3e312_root lin3e312_block lin3e289_level lin3e312_dates lin3e312_cycle.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque DatedInv lin3e290_sizes.sized block_prices output cntA fields cost.
Theorem cycle_payments n irr l Rt v x u y a j w A b m k top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in
 2<=A -> q<cycle_length m ->
 uniform (S m) (table_at ka v x u y a j w) ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+2) ->
 DatedInv n N l Rt ds A z Q top c ->
 (charges q ka ds (p m) A z Q top <-> block_prices ka A b m Q q) /\
 (block_prices ka A b m Q q ->
   fields q ka ds (p m) A z Q top=output ka v x u y a j w A b m (S k) Q top q).
Proof.
 intros ka N d f p ds z Q B U G W T.
 pose proof (dated_budget _ _ _ _ _ _ _ _ _ _ T) as J.
 pose proof (aligned_cycle A b m (S k) q U) as Y.
 pose proof (entry_count b m k) as M.
 destruct (cost_equivalence n irr l Rt v x u y a j w A b m (S k) Q top c 2 q
    B M Y G W J T) as [F Eq].
 pose proof (size_bill n irr l Rt v x u y a j w A b m (S k) Q top c q B M Y G J T) as R.
 pose proof (cycle_numbers n irr l Rt v x u y a j w A b m k top c q T) as V.
 split.
 - exact (iff_trans F (iff_trans R V)).
 - intro H. exact (Eq (proj2 R (proj2 V H))).
Qed.
Lemma last_charge q ka ds e A z Q top :
 charges q ka ds e A z Q top -> ~charges (S q) ka ds e A z Q top ->
 ~canPay ds e z (Q+q) (currentR ka A (Q+q)) (fields q ka ds e A z Q top).
Proof.
 intros H F P. apply F. intros i L.
 destruct (lt_dec i q) as [Y|N];[exact (H i Y)|].
 replace i with q by lia. exact P.
Qed.
