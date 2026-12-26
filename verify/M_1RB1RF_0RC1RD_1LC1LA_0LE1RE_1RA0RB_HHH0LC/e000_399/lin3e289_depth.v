From BusyCoq Require TM.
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
From L3 Require Import lin3e259_block lin3e221_loop lin3e228_loop lin3e264_layout lin3e255_depth lin3e255_stride lin3e282_join lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_flow lin3e284_depth lin3e287_level lin3e288_table lin3e289_lower lin3e289_level.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition EndpointLaw depth :=
 forall n irr l Rt v x u y a j w A b m s Q top c look,
 let q:=turns depth in let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> 16*b<=Q -> m<=extraCount b Q -> Q+q<=due m b s ->
 synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 2<=look -> window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A (Q+q)<=N -> cost ka v x u y a j w A b m s Q top q ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+2^depth /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt ds A z (Q+q) (output ka v x u y a j w A b m s Q top q) dst.
Local Opaque DatedInv cost output cntA fields charges due.
Theorem endpoint_law depth : 3<=depth -> SpanDepthInv depth -> EndpointLaw depth.
Proof.
 intros D Span n irr l Rt v x u y a j w A b m s Q top c look q ka N d f p ds z
    B L M U Y G J W R Test T.
 assert (Bound:2*pairsAt A Q<=N) by (clear - R;unfold pairsAt in *;lia).
 destruct (cost_equivalence n irr l Rt v x u y a j w A b m s Q top c look q
    B M Y G W Bound T) as [F E].
 destruct (Span n irr l Rt v x u y a j w A b m s Q top c look
    B L M ltac:(unfold q in U;lia) J W R (proj2 F Test) T) as (dst & P & H).
 split;[rewrite <-(chunks_at_depth depth D);unfold q,pairsAt;lia|].
 exists dst. split;[exact P|].
 assert (No:after_due m b s (Q+turns depth)=m).
 { unfold after_due. destruct (Nat.ltb_spec (due m b s) (Q+turns depth));[unfold q in U;lia|reflexivity]. }
 rewrite No in H. unfold ka. rewrite <-(E Test). exact H.
Qed.
Definition DepthInv depth :=
 SpanDepthInv depth /\ EndpointLaw depth /\ RejoinDepthInv depth.
Theorem depth_successor depth :
 3<=depth -> DepthInv depth -> DepthInv (S depth).
Proof.
 intros D [H [_ R]]. pose proof (span_successor depth D H) as S0.
 exact (conj S0 (conj (endpoint_law (S depth) ltac:(lia) S0) (rejoin_successor depth D R))).
Qed.
Theorem all_depths depth : 3<=depth -> DepthInv depth.
Proof.
 intro H. induction H.
 - exact (conj one_span (conj (endpoint_law 3 (le_n _) one_span) (rejoin_induction 3 (le_n _)))).
 - apply depth_successor;assumption.
Qed.
