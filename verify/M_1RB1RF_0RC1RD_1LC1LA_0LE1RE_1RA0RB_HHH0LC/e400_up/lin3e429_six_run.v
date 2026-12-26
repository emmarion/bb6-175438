From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e429_block_run lin3e429_six.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e401_six lin3e392_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e390_edge.at_request lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short.
Local Opaque remSix lin3e429_block.capped_request.
From L3 Require Import lin3e429_six.
Theorem blank_loose_5116 : loose_request 2 remSix 0 5116 5100 1273.
Proof.
 exact (assess_loose 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six eq_refl (proj2 six_train) lin3e429_block_run.blank_capped_5116).
Qed.
