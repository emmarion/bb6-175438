From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e422_six_run lin3e423_start.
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
Local Opaque lin3e283_test.canPay lin3e273_local.payable lin3e261_pay.birthOK lin3e258_forecast.forecast lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e412_wide.wide_request lin3e391_column.column_input.
Local Opaque remSix lin3e422_six.priced_date.
From L3 Require Import lin3e423_start.
Theorem blank_funded_four : funded_four 2 remSix 0.
Proof.
 exact (fund_four 2 remSix 0 ltac:(lia) initial_tests_six front_lifts_six eq_refl
   (proj2 six_train) lifts_at_six lin3e422_six_run.blank_priced112).
Qed.
