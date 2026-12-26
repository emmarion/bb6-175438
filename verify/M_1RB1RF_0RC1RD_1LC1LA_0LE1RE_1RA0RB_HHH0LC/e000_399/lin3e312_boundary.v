From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e263_age lin3e259_block lin3e221_loop lin3e255_run lin3e283_test lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_level lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e284_flow lin3e309_factors lin3e310_payment lin3e312_test lin3e307_dates lin3e312_root lin3e310_span lin3e289_level lin3e312_cycle lin3e312_charge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque DatedInv output fields block_prices local_price currentR charges cntA canPay.
Theorem first_refusal n irr l Rt v x u y a j w A b m k top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 5<=ka -> 2<=A -> 0<q -> S q<cycle_length m ->
 uniform (S m) (table_at ka v x u y a j w) ->
 block_prices ka A b m Q q -> ~block_prices ka A b m Q (S q) ->
 local_price ka 0 (established A 1 b) Q (root_value ka A Q) (S q) ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 ~canPay ds (p m) z (Q+q) (currentR ka A (Q+q)) out /\
 exists dst, c -[tm]->+ dst /\ DatedInv n N l Rt ds A z (Q+q) out dst.
Proof.
 intros ka N d f p ds z Q out K B P U G Good Bad Base T.
 assert (L:q<cycle_length m) by lia.
 destruct (cycle_prefix n irr l Rt v x u y a j w A b m k top c q
  K B (conj P L) G Good T) as [C Path].
 split;[exact C|]. split;[|exact Path].
 destruct (dated_start _ _ _ _ _ _ _ _ _ _ T) as [E H].
 pose proof (proj1 (root_local ka v A b Q (S q) ltac:(lia)) Base) as Fit.
 pose proof (proj1 (root_block n irr A Q (S q) v 1 b B E H ltac:(lia)
   (or_intror K) Fit)) as W.
 pose proof (window_shrink _ _ _ _ (q-1+2) W ltac:(lia) ltac:(lia)) as W0.
 destruct (cycle_payments n irr l Rt v x u y a j w A b m k top c q B L G W0 T) as [I O].
 destruct (cycle_payments n irr l Rt v x u y a j w A b m k top c (S q) B U G W T) as [J _].
 assert (No:~charges (S q) ka ds (p m) A z Q top) by (intro C1;exact (Bad (proj1 J C1))).
 pose proof (last_charge q ka ds (p m) A z Q top (proj2 I Good) No) as Miss.
 assert (R:fields q ka ds (p m) A z Q top=out) by exact (O Good).
 rewrite <-R. exact Miss.
Qed.
