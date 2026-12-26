From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e255_depth lin3e257_measured lin3e259_block lin3e264_layout lin3e268_profile lin3e283_live lin3e283_request lin3e284_shelf lin3e287_level lin3e288_table lin3e289_depth lin3e289_level lin3e289_lower lin3e290_level lin3e290_middle lin3e290_tail lin3e41_fin lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e221_loop lin3e228_loop lin3e264_layout lin3e255_depth lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_level lin3e288_table lin3e289_lower lin3e289_level lin3e289_depth lin3e290_middle lin3e290_tail lin3e290_level.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition WindowEndpoint depth :=
 forall n irr l Rt v x u y a j w A b m s Q top c look,
 let q:=turns depth in let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> 16*b<=Q -> m<=extraCount b Q -> Q+q<=due m b s ->
 lin3e289_lower.synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 2<=look -> window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A (Q+q)<=N -> headroom A Q q look ->
 remaining m (table_at ka v x u y a j w) z Q (currentR ka A Q) q ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+2^depth /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt ds A z (Q+q) (output ka v x u y a j w A b m s Q top q) dst.
Local Opaque DatedInv cost output cntA lin3e284_flow.fields lin3e284_flow.charges due.
Theorem window_endpoint depth : DepthInv depth -> WindowEndpoint depth.
Proof.
 intros [_ [Law _]] n irr l Rt v x u y a j w A b m s Q top c look q ka N d f p ds z
   B L M U Y G J W R O T H.
 assert (Bound:2*pairsAt A Q<=N) by (clear - R;unfold pairsAt in *;lia).
 pose proof (proj2 (cost_tail n irr l Rt v x u y a j w A b m s Q top c look q
   B M Y G J O W Bound H) T) as Test.
 exact (Law n irr l Rt v x u y a j w A b m s Q top c look B L M U Y G J W R Test H).
Qed.
Definition WindowDepthInv depth := DepthInv depth /\ WindowEndpoint depth.
Theorem window_successor depth :
 3<=depth -> WindowDepthInv depth -> WindowDepthInv (S depth).
Proof.
 intros D [H _]. pose proof (depth_successor depth D H) as T.
 exact (conj T (window_endpoint _ T)).
Qed.
Theorem window_depths depth : 3<=depth -> WindowDepthInv depth.
Proof.
 intro H. induction H.
 - pose proof (all_depths 3 (le_n _)) as T. exact (conj T (window_endpoint _ T)).
 - apply window_successor;assumption.
Qed.
