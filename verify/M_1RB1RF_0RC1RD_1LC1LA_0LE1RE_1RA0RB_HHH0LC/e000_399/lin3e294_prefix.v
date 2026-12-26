From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e255_run lin3e257_measured lin3e259_block lin3e264_height lin3e264_layout lin3e264_step lin3e268_profile lin3e273_depth lin3e283_request lin3e284_period lin3e287_level lin3e288_table lin3e289_bridge lin3e289_level lin3e289_lower lin3e41_fin.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e259_block lin3e264_layout lin3e268_profile.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e137_cnt lin3e228_loop lin3e264_step lin3e41_fin lin3e255_run lin3e257_measured lin3e273_depth lin3e221_loop lin3e289_level lin3e289_lower lin3e289_bridge lin3e284_period lin3e283_request lin3e287_level lin3e288_table lin3e264_height.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma before_request b q m : q+1=16*b+cycle_length m -> extraCount b q=m.
Proof.
 unfold cycle_length,extraCount. intro E.
 pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia)) as Pos.
 assert (H:band (q-16*b) (S (S m))).
 { unfold band. split;[lia|]. split;[lia|]. right.
   replace (S (S m)-1) with (S m) by lia.
   pose proof (Nat.pow_nonzero 4 (S m) ltac:(lia)).
   rewrite Nat.pow_succ_r' in E. lia. }
 rewrite (band_height _ _ H). lia.
Qed.
Local Opaque compactInv cost output cntA lin3e273_turn.fees higher.
Lemma at_request n irr l Rt v x u y a j w A b m Q top c look i :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 extraCount b Q=m -> Q+i+1=16*b+cycle_length m ->
 synced (S m) (delayed A b m 0) Q i -> uniform (S m) (table_at ka v x u y a j w) ->
 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> cost ka v x u y a j w A b m 0 Q top i ->
 compactInv n N l Rt d f p A b Q top c ->
 exists dst, compactInv n N l Rt d f p A b (Q+i) z dst.
Proof.
 intros ka N d f p z C Date Sync U B L W V J Test H.
 destruct (compact_cost n irr l Rt v x u y a j w A b m Q top c look i
    B C (before_request b (Q+i) m Date) Sync U W V J H) as [F Same].
 specialize (Same Test). fold ka d f p z in Same. rewrite <-Same.
 destruct i as [|i].
 - rewrite Nat.add_0_r. exists c. exact H.
 - assert (Bound:2*pairsAt A (Q+S i)<=N) by (clear - J;unfold pairsAt in *;lia).
   assert (Win:window ka (indexAt A Q) (waitingAt A Q) (S i-1+look))
      by (eapply window_shrink;[exact V|lia|lia]).
   destruct (all_blocks (S i) ltac:(lia) n irr l Rt v x u y a j w A b Q top c look
     B L W Win Bound (proj2 F Test) H) as (dst & _ & End).
   exists dst. exact End.
Qed.
