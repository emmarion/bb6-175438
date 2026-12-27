From L3 Require Import e227_to_e335_child e232_to_e493_land e235_to_e538_residue e239_to_e506_start e252_to_e391_range e259_to_i38_budget
 e267_to_e581_range e272_to_e317_one e305_to_e312_root e307_to_xi2_seed e38_to_e579_speed e74_to_e196_spill.
From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e221_loop.
Import lin3e41_fin lin3e259_block lin3e221_loop lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf
 lin3e284_period lin3e287_level lin3e288_table lin3e290_sizes lin3e307_dates lin3e312_root lin3e312_block lin3e289_level lin3e312_slice lin3e312_dates.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque DatedInv sized block_prices output cntA.
Theorem cycle_numbers n irr l Rt v x u y a j w A b m k top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in
 DatedInv n N l Rt ds A z Q top c ->
 (sized (S m) (table_at ka v x u y a j w) z Q (currentR ka A Q) q <->
  block_prices ka A b m Q q).
Proof.
 intros ka N d f p ds z Q T.
 assert (B:0<cycle_length m) by (unfold cycle_length;pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia));lia).
 exact (block_criterion n irr l Rt v x u y a j w A b m (S k) Q top c q
  (entry_count b m k) (sync_zero _ _ _ _ (aligned_cycle A b m (S k) 0 B)) T).
Qed.
Theorem cycle_prefix n irr l Rt v x u y a j w A b m k top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in
 5<=ka -> 2<=A -> 0<q<cycle_length m ->
 uniform (S m) (table_at ka v x u y a j w) ->
 block_prices ka A b m Q q ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt ds A z (Q+q) (output ka v x u y a j w A b m (S k) Q top q) dst.
Proof.
 intros ka N d f p ds z Q K B [P U] G Pay T.
 assert (L:16*b<=Q) by (unfold Q,cycle_at;lia).
 exact (arithmetic_span q P n irr l Rt v x u y a j w A b m (S k) Q top c
   B L (entry_count b m k) (next_due b m (S k) q U)
   (aligned_cycle A b m (S k) q U) G (or_intror K) Pay T).
Qed.
