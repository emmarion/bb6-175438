From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e432_six_run lin3e432_window lin3e434_test lin3e435_six.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e401_six lin3e392_lift lin3e432_window lin3e434_test.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short lin3e258_forecast.forecast lin3e299_pay.reset_rows lin3e137_cnt.cntA.
Local Opaque remSix lin3e432_six.fresh_loose.
From L3 Require Import lin3e435_six.
Theorem blank_6748 : loose_limit 2 remSix 0 203 6748 6732 1681.
Proof.
 exact (at_limit 2 remSix 0 _ _ _ 203 2 initial_tests_six front_lifts_six lifts_at_six
   (proj1 clocks592) (proj2 clocks592) six_prices (proj2 six_refusal) ltac:(lia)
   (proj2 (window_5124 205) ltac:(lia)) lin3e432_six_run.blank_date_5124).
Qed.
