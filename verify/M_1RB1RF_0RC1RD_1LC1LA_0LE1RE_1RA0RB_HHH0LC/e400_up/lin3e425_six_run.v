From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e423_six_run lin3e424_lifts lin3e425_six.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e401_six lin3e392_lift lin3e424_lifts.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e390_edge.at_request lin3e393_stop.short_at lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt.
Local Opaque remSix lin3e423_six.four_short.
From L3 Require Import lin3e425_six.
Theorem blank_stopped_3068 : four_stopped 2 remSix 0 3068 3052 761.
Proof.
 exact (step_four 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six
   fifth_digit lin3e423_six_run.blank_short_3068).
Qed.
