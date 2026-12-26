From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e257_measured lin3e259_block lin3e264_layout lin3e268_profile lin3e283_live lin3e283_request lin3e283_scheme lin3e284_flow lin3e284_shelf lin3e285_index lin3e287_level lin3e288_table lin3e289_cost lin3e289_lower lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e221_loop lin3e228_loop lin3e38_k2 lin3e264_layout lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_flow lin3e285_index lin3e287_level lin3e288_table lin3e289_lower lin3e289_cost.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cost ka v x u y a j w A b m s Q top q :=
 cost_at (S m) (table_at ka v x u y a j w) (delayed A b m s) Q (currentR ka A Q) top q.
Definition output ka v x u y a j w A b m s Q top q :=
 result_at (S m) (table_at ka v x u y a j w) (delayed A b m s) Q (currentR ka A Q) top q.
Local Opaque higher cost_at result_at fields lin3e227_relay.balanceAt charges history payable_at TowD lin3e34_tr.First lin3e258_scale.fixedClass lin3e287_feed.affine_feed TInv lin3e257_budget.betweenD rows_at scheduled cntA.
Theorem cost_equivalence n irr l Rt v x u y a j w A b m s Q top c look q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> m<=extraCount b Q ->
 synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (charges q ka ds (p m) A z Q top <-> cost ka v x u y a j w A b m s Q top q) /\
 (cost ka v x u y a j w A b m s Q top q ->
   fields q ka ds (p m) A z Q top=output ka v x u y a j w A b m s Q top q).
Proof.
 intros ka N d f p ds z B M W G0 V J [X T].
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 pose proof (initial_feed ka v A Q look q ltac:(unfold ka,level;lia) B V) as F.
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 pose proof (prefix_cost (S m) (profile d f p) z Q (currentR ka A Q) (feed ka A Q) top st t q) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 specialize (G D). specialize (G (hres2_K ka ltac:(unfold ka,level;lia)) (proj1 T)).
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 specialize (G Head X W G0 F).
 rewrite <-root_charges,<-root_history. exact G.
Qed.
