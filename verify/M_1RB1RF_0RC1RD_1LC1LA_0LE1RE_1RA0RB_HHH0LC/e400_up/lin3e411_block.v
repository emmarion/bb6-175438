From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e228_loop lin3e229_window lin3e245_window lin3e257_measured lin3e262_seed lin3e374_dates lin3e388_link lin3e389_date lin3e390_depth lin3e390_edge lin3e390_guard lin3e411_clock lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e262_seed.
Import ListNotations.
From L3 Require Import lin3e390_depth lin3e245_window lin3e388_link lin3e389_date lin3e390_edge lin3e390_guard lin3e228_loop lin3e374_dates lin3e257_measured lin3e229_window lin3e411_clock.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e369_relay.RelayAt lin3e280_gap.rebuild.
Theorem full_block m n irr l R top src :
 let ka:=level n in let D:=highTable ka in let ds:=threeD ka 3 in
 let Q:=start3 m in let out:=outputB 2 D ka irr highMode 8 Q top 63 in
 lifts ka 3 -> lifts3 ka 3 ->
 window ka (indexB irr 8 Q) (waitB irr 8 Q) (63-1+extra3 m) ->
 c0 -[tm]->+ src -> DatedBoth n irr l R ds 8 highMode Q top src ->
 first_request ds (D 3) highMode Q 63 /\
 exists dst,c0 -[tm]->+ dst /\ at_request n irr l R ds 8 highMode (Q+63) out dst.
Proof.
 intros ka D ds Q out L M W Path Start.
 assert (K:3<=ka) by (unfold ka,level;lia).
 exact (priced_request 2 n irr l R 3 (ka+7) (ka+8) 3 0 0 0 8 highMode Q top src (extra3 m) 63 (bits3 m) c0 ltac:(lia)
  (sizes_ok ka 3 3 K) (high_uniform ka K L M) (phase3 m)
  (request3 m (lowD ka 3) (middle ka 3) (highD ka) (D 3))
  (proj1 (cover3 m)) (rate3 m) ltac:(unfold extra3;lia) W
  (span_room n irr 8 Q _ 63 W ltac:(unfold extra3;lia)) Path Start).
Qed.
