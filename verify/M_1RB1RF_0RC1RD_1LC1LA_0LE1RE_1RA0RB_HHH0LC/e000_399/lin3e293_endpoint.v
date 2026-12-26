From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e221_loop lin3e228_loop lin3e255_depth lin3e255_stride lin3e257_measured lin3e259_block lin3e263_age lin3e263_scheme lin3e264_layout lin3e264_step lin3e268_profile lin3e270_complete lin3e277_live lin3e279_rows lin3e281_clear lin3e283_live lin3e283_request lin3e284_period lin3e287_level lin3e288_table lin3e289_bridge lin3e289_level lin3e289_lower lin3e292_room lin3e293_depth lin3e293_unwind lin3e41_fin lin3m2_ahalf lin3r_rules.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_live lin3e255_depth lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e279_rows lin3e137_cnt lin3e228_loop lin3e264_step lin3e41_fin lin3e257_measured lin3e270_complete lin3e255_stride lin3e221_loop lin3m2_ahalf lin3e281_clear lin3e292_room lin3e293_unwind lin3e293_depth lin3e289_level lin3e289_lower lin3e289_bridge lin3e283_live lin3e284_period lin3e283_request lin3e287_level lin3e288_table.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque cost output compactInv lin3e263_live.LiveInv lin3e264_forecast.predict lin3e273_turn.fees stop_turn cntA separation.
Theorem direct_endpoint depth m n irr l Rt w0 x u y a j w A b Q top c look i span :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka w0 in let f:=d3K ka x u y in let p:=higher ka a j w in
 let z:=output ka w0 x u y a j w A b m 0 Q top i in
 extraCount b Q=m -> extraCount b (Q+i)=m ->
 synced (S m) (delayed A b m 0) Q i -> uniform (S m) (table_at ka w0 x u y a j w) ->
 3<=depth -> i<turns depth -> 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> cost ka w0 x u y a j w A b m 0 Q top i ->
 stop_turn ka d f p A b (Q+i) z ->
 compactInv n N l Rt d f p A b Q top c ->
 separation (child_size (layout d f p b (Q+i))) span ->
 WOv (S (S span)) *> 0inf=den Rt 0inf ->
 2*pairsAt A (Q+i+1)=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 Q+i+1=16*b+cycle_length m /\
 let ds:=layout d f p b (Q+i) in
 let r:=currentR ka A (Q+i) in
 let answer:=receipt ds (buildAt ds (established A 1 b) (Q+i) r z) r span in
 exists R dst, rebuilt_tail ds span answer R /\ c -[tm]->+ dst /\
   DatedInv n N l R ds A (delayed A b m 1) (Q+i+1) (empty_top z (snd answer)) dst.
Proof.
 intros ka N d f p z C E Sync U D I0 B L W V J Test T H R S0a.
 destruct (compact_cost n irr l Rt w0 x u y a j w A b m Q top c look i
    B C E Sync U W V J H) as [F Same].
 specialize (Same Test). fold ka d f p z in Same. rewrite <-Same in T |- *.
 split;[unfold pairsAt;lia|]. split;[rewrite <-chunks_at_depth by exact D;lia|].
 pose proof (stop_date ka d f p A b (Q+i) _ ltac:(lia) T) as Date. rewrite E in Date.
 split;[exact Date|].
 destruct (proj2 (direct_induction depth D) n irr l Rt w0 x u y a j w A b Q top c look i span
    I0 B L W V J (proj2 F Test) T H R S0a) as (rear & dst & X & Path & Live).
 exists rear,dst. split;[exact X|]. split;[exact Path|].
 assert (Bound:2*pairsAt A (Q+i)<=N) by (clear - J;unfold pairsAt in *;lia).
 pose proof (level_profile (S n) irr (Q+i) A b a j w w0 x u y Bound) as D0.
 cbv zeta in D0. replace (S n+3) with ka in D0 by(unfold ka,level;lia).
 refine (start_clock n N l rear (ka+5) (ka+6) w0 (f::map p (seq 0 (extraCount b (Q+i))))
   A 1 b (Q+i+1) _ dst (S m) 1 _ D0 Live).
 cbn [length]. rewrite map_length,seq_length,E. lia.
Qed.
