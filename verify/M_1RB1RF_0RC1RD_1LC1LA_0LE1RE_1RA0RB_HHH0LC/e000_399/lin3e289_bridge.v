From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e255_run lin3e257_measured lin3e259_block lin3e264_forecast lin3e264_layout lin3e264_step lin3e268_profile lin3e273_turn lin3e283_live lin3e283_request lin3e284_shelf lin3e287_level lin3e288_table lin3e289_level lin3e289_lower lin3e289_zero lin3e41_fin.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e221_loop lin3e228_loop lin3e264_layout lin3e264_step lin3e255_run lin3e264_forecast lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e273_turn lin3e284_shelf lin3e287_level lin3e288_table lin3e289_lower lin3e289_level lin3e289_zero.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque cost output lin3e284_flow.charges lin3e284_flow.fields fees predict cntA higher DatedInv.
Theorem compact_cost n irr l Rt v x u y a j w A b m Q top c look i :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 2<=A -> extraCount b Q=m -> extraCount b (Q+i)=m ->
 synced (S m) (delayed A b m 0) Q i -> uniform (S m) (table_at ka v x u y a j w) ->
 2<=look -> window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> compactInv n N l Rt d f p A b Q top c ->
 (fees i ka d f p A b Q top <-> cost ka v x u y a j w A b m 0 Q top i) /\
 (cost ka v x u y a j w A b m 0 Q top i ->
   predict i ka d f p A b Q top=output ka v x u y a j w A b m 0 Q top i).
Proof.
 intros ka N d f p B C E Y G L W J T.
 assert (Bound:2*pairsAt A Q<=N) by (clear - J;unfold pairsAt in *;lia).
 pose proof (shelf_ok n irr Q A b a j w v x u y m (Nat.eq_le_incl _ _ (eq_sym C)) Bound) as D.
 unfold compactInv,layout in T. rewrite C in T.
 assert (Start:DatedInv n N l Rt (shelf d f p m) A (delayed A b m 0) Q top c).
 { refine (start_clock n N l Rt (ka+5) (ka+6) v (f::map p (seq 0 m))
     A 1 b Q top c (S m) 0 _ D T).
   cbn [length]. rewrite length_map,length_seq. lia. }
 assert (Win:window ka (indexAt A Q) (waitingAt A Q) (i-1+look))
    by (eapply window_shrink;[exact W|lia|lia]).
 rewrite <-(same_cost i ka d f p A b m Q top C E),<-(same_fields i ka d f p A b m Q top C E).
 exact (cost_equivalence n irr l Rt v x u y a j w A b m 0 Q top c look i
    B (Nat.eq_le_incl _ _ (eq_sym C)) Y G Win Bound Start).
Qed.
