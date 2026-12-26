From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e430_six_run lin3e432_six.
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
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short lin3e258_forecast.forecast lin3e299_pay.reset_rows.
Local Opaque remSix lin3e430_six.ready_loose.
From L3 Require Import lin3e432_six.
Theorem blank_date_5124 : fresh_loose 2 remSix 0 5124 5108 1275.
Proof.
 exact (date_four 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six
   lin3e430_six_run.blank_ready_5116).
Qed.
