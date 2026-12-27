(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Helper TM.
From L3 Require Import b2_to_e25_far2 e17_to_f74_low e227_to_e335_child e227_to_e610_mature e232_to_e493_land e235_to_e538_residue e239_to_e506_start
 e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e264_to_e297_weight e267_to_e581_range e272_to_e317_one e289_to_f80_f31_ten e292_to_e624_price
 e293_to_e347_tail e38_to_e579_speed e74_to_e196_spill m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e293_endpoint.
Import lin3e277_live lin3e255_depth lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e263_age lin3r_rules lin3b2_rle lin3e279_rows
 lin3e137_cnt lin3e228_loop lin3e264_step lin3e41_fin lin3e257_measured lin3e270_complete lin3e255_stride lin3e221_loop lin3m2_ahalf lin3e281_clear
 lin3e292_room lin3e293_unwind lin3e293_depth lin3e289_level lin3e289_lower lin3e289_bridge lin3e283_live lin3e284_period lin3e283_request
 lin3e287_level lin3e288_table.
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
End lin3e293_endpoint.

Module lin3e294_edge.
Import lin3e41_tow lin3e255_depth lin3e259_block lin3e264_layout lin3e268_profile lin3e263_age lin3r_rules lin3b2_rle lin3e279_rows lin3e137_cnt
 lin3e228_loop lin3e264_step lin3e20_zone lin3e41_fin lin3e257_measured lin3e221_loop lin3m2_ahalf lin3e281_clear lin3e292_room lin3e292_choose
 lin3e293_walk lin3e293_unwind lin3e289_level lin3e289_lower lin3e283_live lin3e284_period lin3e283_request lin3e287_level lin3e288_table
 lin3e284_shelf lin3e293_endpoint lin3e294_gate lin3e294_result lin3e294_compact lin3e294_prefix lin3e93_sweep.
Local Opaque compactInv cost output cntA lin3e273_turn.fees higher finish last_counter edge_test lin3e263_scheme.buildAt DatedInv receipt
 lin3e277_live.stop_turn.
Theorem arithmetic_edge depth m n irr l Rt v x u y a j w A b Q top c look i span :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A (Q+i) in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let answer:=finish (D (S m)) (last_counter (S m) D mode (Q+i) r) z span in
 extraCount b Q=m -> Q+i+1=16*b+cycle_length m ->
 synced (S m) (delayed A b m 0) Q i -> uniform (S m) D ->
 3<=depth -> i<turns depth -> 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> cost ka v x u y a j w A b m 0 Q top i ->
 edge_test (S m) D mode (Q+i) r z -> separation q span ->
 compactInv n N l Rt d f p A b Q top c -> WOv (S (S span)) *> 0inf=den Rt 0inf ->
 2*pairsAt A (Q+i+1)=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 exists R dst, afterWord (fst answer) (sizeAt (fst answer) q span)=den R 0inf /\
 (2<=snd answer)%N /\ (p4 (span+q)<=Z.of_N (snd answer-2))%Z /\
 c -[tm]->+ dst /\
 DatedInv n N l R (shelf d f p m) A (delayed A b m 1) (Q+i+1) (empty_top z (snd answer)) dst.
Proof.
 intros ka N d f p D mode r q z answer C Date Sync U Hd I0 B L W V J Cost Test Sep H Tail.
 pose proof (before_request b (Q+i) m Date) as E.
 destruct (at_request n irr l Rt v x u y a j w A b m Q top c look i
    C Date Sync U B L W V J Cost H) as (mid & At).
 assert (Bound:2*pairsAt A (Q+i)<=N) by (clear - J;unfold pairsAt in *;lia).
 destruct (compact_edge n irr l Rt v x u y a j w A b (Q+i) z mid m span
    E Date U Bound At) as (Size & Gate & Amount).
 specialize (Amount Test). fold ka d f p r mode D answer in Amount.
 fold ka d f p D q in Size.
 assert (S0a:separation (child_size (layout d f p b (Q+i))) span) by (rewrite Size;exact Sep).
 destruct (direct_endpoint depth m n irr l Rt v x u y a j w A b Q top c look i span
   C E Sync U Hd I0 B L W V J Cost (proj2 Gate Test) H S0a Tail)
   as (Count & Limit & _ & R & dst & Back & Run & End).
 fold ka N d f p r z mode in Back,End. rewrite Amount in Back,End.
 unfold rebuilt_tail in Back. rewrite Size in Back.
 unfold layout in End. rewrite E in End.
 destruct Back as (F & G & P).
 exact (conj Count (conj Limit (ex_intro _ R (ex_intro _ dst
   (conj F (conj G (conj P (conj Run End)))))))).
Qed.
End lin3e294_edge.
